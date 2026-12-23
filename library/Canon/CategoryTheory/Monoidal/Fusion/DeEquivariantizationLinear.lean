import Canon.CategoryTheory.Monoidal.Fusion.FiberCategory.ModEquivalence
import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantizationMonoidal.Defs
import Canon.CategoryTheory.Monoidal.ModLinear
import Canon.CategoryTheory.Monoidal.TransportLinear

noncomputable section

universe v₁ u₁ u v₂ u₂ v₃ u₃

open CategoryTheory MonoidalCategory CategoryTheory.MonObj CategoryTheory.Idempotents

namespace CategoryTheory

namespace Idempotents

variable {C : Type u₂} {E : Type u₃} [Category.{v₂} C] [Category.{v₃} E] [Preadditive C]
  [Preadditive E] {F : C ⥤ E}

/-- The Karoubi extension of an additive functor is additive: its value on `f` is `F.map f.f`.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68). -/
instance functorExtension₂_additive [F.Additive] : ((functorExtension₂ C E).obj F).Additive where
  map_add {_ _ f g} := Karoubi.hom_ext _ _ (F.map_add (f := f.f) (g := g.f))

/-- The equivalence `equivalenceOfRetracts` (Karoubi extension of `F`, then the inverse of
`toKaroubi`) has additive functor when `F` is additive.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68). -/
theorem equivalenceOfRetracts_functor_additive [hFa : F.Additive] (hE : IsIdempotentComplete E)
    (hF : F.FullyFaithful)
    (hr : ∀ M : E, ∃ (X : C) (i : M ⟶ F.obj X) (r : F.obj X ⟶ M), i ≫ r = 𝟙 M) :
    (equivalenceOfRetracts hE hF hr).functor.Additive :=
  inferInstanceAs (((functorExtension₂ C E).obj F) ⋙ (toKaroubiEquivalence E).inverse).Additive

section Linear

open scoped CategoryTheory.Idempotents.Karoubi

variable (k : Type u) [Semiring k] [Linear k C] [Linear k E]

/-- The Karoubi extension of a `k`-linear functor is `k`-linear (hom-wise linear structures).
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68). -/
instance functorExtension₂_linear [F.Linear k] : ((functorExtension₂ C E).obj F).Linear k where
  map_smul f r := Karoubi.hom_ext _ _ (F.map_smul r f.f)

/-- `toKaroubi`, as the functor of `toKaroubiEquivalence`, is `k`-linear.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68). -/
instance toKaroubiEquivalence_functor_linear [IsIdempotentComplete E] :
    (toKaroubiEquivalence E).functor.Linear k where
  map_smul _ _ := Karoubi.hom_ext _ _ rfl

/-- The equivalence `equivalenceOfRetracts` has `k`-linear functor when `F` is `k`-linear.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68). -/
theorem equivalenceOfRetracts_functor_linear [hFl : F.Linear k] (hE : IsIdempotentComplete E)
    (hF : F.FullyFaithful)
    (hr : ∀ M : E, ∃ (X : C) (i : M ⟶ F.obj X) (r : F.obj X ⟶ M), i ≫ r = 𝟙 M) :
    (equivalenceOfRetracts hE hF hr).functor.Linear k := by
  change (((functorExtension₂ C E).obj F) ⋙ (toKaroubiEquivalence E).inverse).Linear k
  infer_instance

end Linear

end Idempotents

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [Preadditive D]
  [MonoidalPreadditive D]

namespace FreeModules

variable {𝔸 : CentralCommAlgebra D}

/-- `toMod : FreeModules 𝔸 ⥤ Mod D A` is additive: `A ◁ (f + g) = A ◁ f + A ◁ g`.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68). -/
instance toMod_additive : (toMod 𝔸).Additive where
  map_add {_ Y f g} := Mod.hom_ext _ _ (by
    change 𝔸.obj.1 ◁ (f.hom + g.hom) ≫ (α_ _ _ _).inv ≫ μ[𝔸.obj.1] ▷ Y.obj =
      𝔸.obj.1 ◁ f.hom ≫ (α_ _ _ _).inv ≫ μ[𝔸.obj.1] ▷ Y.obj +
        𝔸.obj.1 ◁ g.hom ≫ (α_ _ _ _).inv ≫ μ[𝔸.obj.1] ▷ Y.obj
    rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp])

/-- `toMod : FreeModules 𝔸 ⥤ Mod D A` is `k`-linear: `A ◁ (r • f) = r • (A ◁ f)`.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68). -/
instance toMod_linear (k : Type u) [Semiring k] [Linear k D] [MonoidalLinear k D] :
    (toMod 𝔸).Linear k where
  map_smul {_ Y} f r := Mod.hom_ext _ _ (by
    change 𝔸.obj.1 ◁ (r • f.hom) ≫ (α_ _ _ _).inv ≫ μ[𝔸.obj.1] ▷ Y.obj =
      r • (𝔸.obj.1 ◁ f.hom ≫ (α_ _ _ _).inv ≫ μ[𝔸.obj.1] ▷ Y.obj)
    rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp])

end FreeModules

namespace CentralFunctor

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  (T : CentralFunctor (Rep.FinDim k G) D)

/-- The functor of `fiberEquiv T : D_G ≌ Mod D A` is additive.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68). -/
instance fiberEquiv_functor_additive [IsIdempotentComplete D] :
    (fiberEquiv T).functor.Additive :=
  Idempotents.equivalenceOfRetracts_functor_additive (hFa := FreeModules.toMod_additive)
    T.mod_isIdempotentComplete FreeModules.fullyFaithfulToMod
    (fun M => (retract_free T M).elim fun i hi => hi.elim fun r h => ⟨⟨M.X⟩, i, r, h⟩)

/-- Additivity: the tensor `deEquivMonoidal T` of `D_G = Mod D A` is additive in each
variable (`MonoidalPreadditive`), when that of `D` is: transported along the additive
equivalence `fiberEquiv T` from the fiber category, whose tensor is additive
(`Karoubi.monoidalPreadditive`, `FreeModules.monoidalPreadditive`).
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68), with §1.1. -/
theorem deEquivMonoidalPreadditive [IsIdempotentComplete D] :
    letI := deEquivMonoidal T; MonoidalPreadditive T.DeEquivariantization :=
  Monoidal.transport_monoidalPreadditive (fiberEquiv T)

section Linear

open scoped CategoryTheory.Idempotents.Karoubi

variable [Linear k D] [MonoidalLinear k D]

/-- The functor of `fiberEquiv T : D_G ≌ Mod D A` is `k`-linear.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68). -/
instance fiberEquiv_functor_linear [IsIdempotentComplete D] :
    (fiberEquiv T).functor.Linear k :=
  Idempotents.equivalenceOfRetracts_functor_linear k (hFl := FreeModules.toMod_linear k)
    T.mod_isIdempotentComplete FreeModules.fullyFaithfulToMod
    (fun M => (retract_free T M).elim fun i hi => hi.elim fun r h => ⟨⟨M.X⟩, i, r, h⟩)

/-- `k`-linearity: the tensor `deEquivMonoidal T` of `D_G = Mod D A` is `k`-linear in
each variable (`MonoidalLinear k`), when that of `D` is: transported along the `k`-linear
equivalence `fiberEquiv T`.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68), with §1.1. -/
theorem deEquivMonoidalLinear [IsIdempotentComplete D] :
    letI := deEquivMonoidal T
    haveI := deEquivMonoidalPreadditive T
    MonoidalLinear k T.DeEquivariantization :=
  Monoidal.transport_monoidalLinear (fiberEquiv T) k

end Linear

end CentralFunctor

end CategoryTheory

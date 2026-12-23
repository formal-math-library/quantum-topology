import Canon.CategoryTheory.Monoidal.Fusion.FiberCategory.RetractFree
import Mathlib.CategoryTheory.Monoidal.Transport

noncomputable section

universe v₁ u₁ u

open CategoryTheory MonoidalCategory CategoryTheory.MonObj CategoryTheory.Idempotents
  CategoryTheory.Separable

namespace CategoryTheory

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]

namespace Mod

/-- Idempotents of `A`-modules split when those of `D` do: the image `Y` of an `A`-linear
idempotent `e` of `M` carries the action `A ⊗ Y → A ⊗ M → M → Y`, and `Y → M → Y` are
`A`-linear. No separability is used.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68). -/
theorem isIdempotentComplete_of [IsIdempotentComplete D] (A : D) [MonObj A] :
    IsIdempotentComplete (Mod D A) := by
  refine ⟨fun M e he => ?_⟩
  obtain ⟨Y, i, p, h₁, h₂⟩ :=
    IsIdempotentComplete.idempotents_split M.X e.hom (congrArg Mod.Hom.hom he)
  have hs1 : η[A] ▷ M.X ≫ γ[A, M.X] = (λ_ M.X).hom := ModObj.one_smul (M := A) M.X
  have hs2 : μ[A] ▷ M.X ≫ γ[A, M.X] = (α_ A A M.X).hom ≫ A ◁ γ[A, M.X] ≫ γ[A, M.X] :=
    ModObj.mul_smul (M := A) M.X
  have hl : γ[A, M.X] ≫ e.hom = A ◁ e.hom ≫ γ[A, M.X] := IsModHom.smul_hom (A := A) (f := e.hom)
  have hp : e.hom ≫ p = p := by rw [← h₂, Category.assoc, h₁, Category.comp_id]
  have hi : i ≫ e.hom = i := by rw [← h₂, reassoc_of% h₁]
  have hs : A ◁ p ≫ A ◁ i ≫ γ[A, M.X] ≫ p = γ[A, M.X] ≫ p := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, h₂, ← reassoc_of% hl, hp]
  let _ : ModObj A Y :=
    { smul := A ◁ i ≫ γ[A, M.X] ≫ p
      one_smul := by
        change η[A] ▷ Y ≫ A ◁ i ≫ γ[A, M.X] ≫ p = (λ_ Y).hom
        rw [← whisker_exchange_assoc, reassoc_of% hs1, leftUnitor_naturality_assoc, h₁,
          Category.comp_id]
      mul_smul := by
        change μ[A] ▷ Y ≫ A ◁ i ≫ γ[A, M.X] ≫ p =
          (α_ A A Y).hom ≫ A ◁ (A ◁ i ≫ γ[A, M.X] ≫ p) ≫ A ◁ i ≫ γ[A, M.X] ≫ p
        rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
          Category.assoc, hs, ← whisker_exchange_assoc, reassoc_of% hs2,
          associator_naturality_right_assoc] }
  refine ⟨⟨Y⟩, Mod.Hom.mk' i ?_, Mod.Hom.mk' p ?_, Mod.hom_ext _ _ h₁, Mod.hom_ext _ _ h₂⟩
  · change (A ◁ i ≫ γ[A, M.X] ≫ p) ≫ i = A ◁ i ≫ γ[A, M.X]
    rw [Category.assoc, Category.assoc, h₂, hl, ← MonoidalCategory.whiskerLeft_comp_assoc, hi]
  · exact hs.symm

end Mod

namespace Idempotents

variable {C : Type*} {E : Type*} [Category C] [Category E] {F : C ⥤ E}

/-- The preimage under a fully faithful `F` of a map of formal summands `(F X, F p) ⟶ (F Y, F q)`
is a map of formal summands `(X, p) ⟶ (Y, q)`.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68). -/
theorem preimage_comm (hF : F.FullyFaithful) {P Q : Karoubi C} (g : F.obj P.X ⟶ F.obj Q.X)
    (hg : F.map P.p ≫ g ≫ F.map Q.p = g) : P.p ≫ hF.preimage g ≫ Q.p = hF.preimage g :=
  hF.map_injective (by rw [Functor.map_comp, Functor.map_comp, hF.map_preimage, hg])

/-- The Karoubi extension of a fully faithful functor is fully faithful, with its preimages.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68). -/
def fullyFaithfulFunctorExtension₂ (hF : F.FullyFaithful) :
    ((functorExtension₂ C E).obj F).FullyFaithful where
  preimage g := ⟨hF.preimage g.f, preimage_comm hF g.f g.comm⟩
  map_preimage g := Karoubi.hom_ext _ _ (hF.map_preimage g.f)
  preimage_map f := Karoubi.hom_ext _ _ (hF.preimage_map f.f)

/-- If every object of `E` is a retract of an object `F X`, the Karoubi extension of a fully
faithful `F` is essentially surjective: `(M, p)` is the image of the summand `r ≫ p ≫ i` of `X`.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68). -/
theorem essSurj_functorExtension₂ (hF : F.FullyFaithful)
    (hr : ∀ M : E, ∃ (X : C) (i : M ⟶ F.obj X) (r : F.obj X ⟶ M), i ≫ r = 𝟙 M) :
    ((functorExtension₂ C E).obj F).EssSurj := ⟨fun Q => by
  obtain ⟨X, i, r, h⟩ := hr Q.X
  obtain ⟨q, hq⟩ : ∃ q, F.map q = r ≫ Q.p ≫ i := ⟨_, hF.map_preimage _⟩
  have hidem : q ≫ q = q := hF.map_injective (by
    rw [Functor.map_comp, hq]
    simp only [Category.assoc, reassoc_of% h, Karoubi.idem_assoc])
  refine ⟨⟨X, q, hidem⟩, ⟨?_⟩⟩
  exact
    { hom := ⟨r ≫ Q.p, by
        change F.map q ≫ (r ≫ Q.p) ≫ Q.p = r ≫ Q.p
        rw [hq]
        simp only [Category.assoc, reassoc_of% h, Karoubi.idem]⟩
      inv := ⟨Q.p ≫ i, by
        change Q.p ≫ (Q.p ≫ i) ≫ F.map q = Q.p ≫ i
        rw [hq]
        simp only [Category.assoc, reassoc_of% h, Karoubi.idem_assoc]⟩
      hom_inv_id := Karoubi.hom_ext _ _ (by
        change (r ≫ Q.p) ≫ Q.p ≫ i = F.map q
        rw [hq]
        simp only [Category.assoc, Karoubi.idem_assoc])
      inv_hom_id := Karoubi.hom_ext _ _ (by
        change (Q.p ≫ i) ≫ r ≫ Q.p = Q.p
        simp only [Category.assoc, reassoc_of% h, Karoubi.idem]) }⟩

/-- For `E` idempotent complete, `F` fully faithful and every object of `E` a retract of an object
`F X`: the Karoubi extension of `F`, followed by the inverse of `toKaroubi`, is an equivalence.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68). -/
def equivalenceOfRetracts (hE : IsIdempotentComplete E) (hF : F.FullyFaithful)
    (hr : ∀ M : E, ∃ (X : C) (i : M ⟶ F.obj X) (r : F.obj X ⟶ M), i ≫ r = 𝟙 M) :
    Karoubi C ≌ E :=
  haveI : ((functorExtension₂ C E).obj F).IsEquivalence :=
    { faithful := (fullyFaithfulFunctorExtension₂ hF).faithful
      full := (fullyFaithfulFunctorExtension₂ hF).full
      essSurj := essSurj_functorExtension₂ hF hr }
  ((functorExtension₂ C E).obj F).asEquivalence.trans (toKaroubiEquivalence E).symm

/-- On an object `X` of `C`, the equivalence `equivalenceOfRetracts` is `F`.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68). -/
def equivalenceOfRetractsObjIso (hE : IsIdempotentComplete E) (hF : F.FullyFaithful)
    (hr : ∀ M : E, ∃ (X : C) (i : M ⟶ F.obj X) (r : F.obj X ⟶ M), i ≫ r = 𝟙 M) (X : C) :
    (equivalenceOfRetracts hE hF hr).functor.obj ((toKaroubi C).obj X) ≅ F.obj X :=
  (toKaroubiEquivalence E).inverse.mapIso
      (((functorExtension₂CompWhiskeringLeftToKaroubiIso C E).app F).app X) ≪≫
    (toKaroubiEquivalence E).unitIso.symm.app _

/-- On `C`, the equivalence `equivalenceOfRetracts` is `F`, naturally: the isomorphism
`toKaroubi ⋙ (Karoubi extension of F) ≅ F ⋙ toKaroubi` of `functorExtension₂`, followed by the
unit of `toKaroubiEquivalence`.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68). -/
def equivalenceOfRetractsIso (hE : IsIdempotentComplete E) (hF : F.FullyFaithful)
    (hr : ∀ M : E, ∃ (X : C) (i : M ⟶ F.obj X) (r : F.obj X ⟶ M), i ≫ r = 𝟙 M) :
    toKaroubi C ⋙ (equivalenceOfRetracts hE hF hr).functor ≅ F :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((functorExtension₂CompWhiskeringLeftToKaroubiIso C E).app F)
      (toKaroubiEquivalence E).inverse ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F (toKaroubiEquivalence E).unitIso.symm ≪≫
    Functor.rightUnitor F

end Idempotents

namespace FreeModules

/-- An `A`-linear map `φ : A ⊗ X ⟶ A ⊗ Y` of free modules is the `A`-linear extension of its
restriction `X ≅ 𝟙 ⊗ X → A ⊗ X → A ⊗ Y` along the unit of `A` (stated over a bare algebra `A`
of `D`, away from the projections of `Center D`).
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68). -/
theorem extend_restrict (A : D) [MonObj A] {X Y : D} (φ : A ⊗ X ⟶ A ⊗ Y)
    (hφ : ((α_ A A X).inv ≫ μ[A] ▷ X) ≫ φ = A ◁ φ ≫ (α_ A A Y).inv ≫ μ[A] ▷ Y) :
    A ◁ (((λ_ X).inv ≫ η[A] ▷ X) ≫ φ) ≫ (α_ A A Y).inv ≫ μ[A] ▷ Y = φ := by
  have key : A ◁ ((λ_ X).inv ≫ η[A] ▷ X) ≫ (α_ A A X).inv ≫ μ[A] ▷ X = 𝟙 _ := by
    rw [MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight, MonObj.mul_one]
    monoidal
  rw [MonoidalCategory.whiskerLeft_comp_assoc, ← hφ, ← Category.assoc, key, Category.id_comp]

variable {𝔸 : CentralCommAlgebra D}

/-- `toMod : FreeModules 𝔸 ⥤ Mod D A` is fully faithful: an `A`-linear `φ : A ⊗ X ⟶ A ⊗ Y` is
`toMod` of its restriction `X ≅ 𝟙 ⊗ X → A ⊗ X → A ⊗ Y` along the unit of `A`, so
`Hom_A(A ⊗ X, A ⊗ Y) ≃ Hom_D(X, A ⊗ Y)`. No separability is used.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68). -/
def fullyFaithfulToMod : (toMod 𝔸).FullyFaithful where
  preimage {X _} φ := ⟨((λ_ X.obj).inv ≫ η[𝔸.obj.1] ▷ X.obj) ≫ φ.hom⟩
  map_preimage φ := Mod.hom_ext _ _
    (extend_restrict 𝔸.obj.1 φ.hom (IsModHom.smul_hom (A := 𝔸.obj.1) (f := φ.hom)))
  preimage_map f := Hom.ext (congrArg Hom.hom (Category.id_comp f))

/-- Every `A`-module `M` is an `A`-linear retract of the free module `A ⊗ M` on its underlying
object (for `A = Fun(G)` by the separability of DGNO Proposition 2.53, `m ↦ Σ e' ⊗ e'' m`). It is
the hypothesis of `fiberEquivOfRetract`; no proof of it is given here.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68). -/
def RetractFree (𝔸 : CentralCommAlgebra D) : Prop :=
  ∀ M : Mod D 𝔸.obj.1, ∃ (i : M ⟶ (toMod 𝔸).obj ⟨M.X⟩) (r : (toMod 𝔸).obj ⟨M.X⟩ ⟶ M),
    i ≫ r = 𝟙 M

/-- Under `RetractFree` and idempotent completeness of `Mod D A`, the Karoubi extension of `toMod`
followed by the inverse of `toKaroubi` is an equivalence `Karoubi (FreeModules 𝔸) ≌ Mod D A`.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68). -/
def fiberEquivOfRetract (hM : IsIdempotentComplete (Mod D 𝔸.obj.1)) (hr : RetractFree 𝔸) :
    Karoubi (FreeModules 𝔸) ≌ Mod D 𝔸.obj.1 :=
  Idempotents.equivalenceOfRetracts hM fullyFaithfulToMod
    (fun M => (hr M).elim fun i hi => hi.elim fun r h => ⟨⟨M.X⟩, i, r, h⟩)

/-- On a free module `A ⊗ X` the equivalence `fiberEquivOfRetract` is `toMod`.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68). -/
def fiberEquivOfRetractObjIso (hM : IsIdempotentComplete (Mod D 𝔸.obj.1)) (hr : RetractFree 𝔸)
    (X : FreeModules 𝔸) :
    (fiberEquivOfRetract hM hr).functor.obj ((toKaroubi _).obj X) ≅ (toMod 𝔸).obj X :=
  Idempotents.equivalenceOfRetractsObjIso hM fullyFaithfulToMod _ X

/-- On free modules the equivalence `fiberEquivOfRetract` is `toMod`, naturally.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68). -/
def fiberEquivOfRetractIso (hM : IsIdempotentComplete (Mod D 𝔸.obj.1)) (hr : RetractFree 𝔸) :
    toKaroubi _ ⋙ (fiberEquivOfRetract hM hr).functor ≅ toMod 𝔸 :=
  Idempotents.equivalenceOfRetractsIso hM fullyFaithfulToMod _

end FreeModules

namespace CentralFunctor

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  (T : CentralFunctor (Rep.FinDim k G) D)

/-- NAMED PROP (B4) of the header, PROVED: `toMod` is fully faithful for `A = T(Fun(G))`.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68). -/
theorem toMod_fullyFaithful :
    Nonempty (FreeModules.toMod (T.commAlgebra (Rep.FinDim.funAlgebra k G))).FullyFaithful :=
  ⟨FreeModules.fullyFaithfulToMod⟩

/-- NAMED PROP (B5) of the header, PROVED: `Mod D A` is idempotent complete when `D` is.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68). -/
theorem mod_isIdempotentComplete [IsIdempotentComplete D] :
    IsIdempotentComplete T.DeEquivariantization :=
  Mod.isIdempotentComplete_of T.algebra

/-- An equivalence
`D_G ≌ Mod D A` pinned to `toMod` on free modules by a NATURAL isomorphism
`toKaroubi ⋙ e.functor ≅ toMod`, so that the transported tensor is determined up to iso.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68). -/
def IsFiberEquiv (e : T.FiberCategory ≌ T.DeEquivariantization) : Prop :=
  Nonempty (toKaroubi _ ⋙ e.functor ≅ FreeModules.toMod (𝔸 T))

/-- The chosen equivalence `D_G ≌ Mod D A`: the Karoubi extension of `toMod` (fully faithful), essentially surjective because every module is a retract of a free one (`retract_free`, by
the separability of DGNO Proposition 2.53), into the idempotent-complete `Mod D A`.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68). -/
def fiberEquiv [IsIdempotentComplete D] : T.FiberCategory ≌ T.DeEquivariantization :=
  FreeModules.fiberEquivOfRetract (𝔸 := 𝔸 T) T.mod_isIdempotentComplete (retract_free T)

/-- The pin of `fiberEquiv`, named: on free modules it is `toMod`, naturally
(`Idempotents.equivalenceOfRetractsIso`, from `functorExtension₂`).
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68). -/
def fiberEquivIso [IsIdempotentComplete D] :
    toKaroubi _ ⋙ (fiberEquiv T).functor ≅ FreeModules.toMod (𝔸 T) :=
  FreeModules.fiberEquivOfRetractIso (𝔸 := 𝔸 T) T.mod_isIdempotentComplete (retract_free T)

/-- The chosen equivalence satisfies the natural-isomorphism pin.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68). -/
theorem fiberEquiv_isFiberEquiv [IsIdempotentComplete D] : T.IsFiberEquiv (fiberEquiv T) :=
  ⟨fiberEquivIso T⟩

/-- NAMED PROP (B6) of the header, for the SECOND ISSUE of `IsFiberEquiv`, PROVED with no
hypothesis: an equivalence `D_G ≌ Mod D A` naturally pinned to `toMod` exists.
See more: DGNO, On braided fusion categories I, §4.2.4, unnumbered, formula (68). -/
theorem fiberEquiv_exists [IsIdempotentComplete D] : ∃ e, T.IsFiberEquiv e :=
  ⟨fiberEquiv T, fiberEquiv_isFiberEquiv T⟩

end CentralFunctor

end CategoryTheory

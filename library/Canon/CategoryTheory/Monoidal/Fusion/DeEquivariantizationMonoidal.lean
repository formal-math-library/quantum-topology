import Canon.CategoryTheory.Monoidal.Fusion.FiberCategory.Comparison
import Canon.CategoryTheory.Monoidal.Fusion.FiberCategory.UnitAlgebra
import Canon.CategoryTheory.Monoidal.Fusion.FiberCategory.RoadBFree
import Canon.CategoryTheory.Monoidal.Fusion.FiberCategory.TrivialGroup
import Canon.CategoryTheory.Monoidal.Fusion.FiberCategory.PrintedForm
import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantizationMonoidal.Defs

noncomputable section

universe v₁ u₁ u

open CategoryTheory MonoidalCategory CategoryTheory.MonObj CategoryTheory.Limits
  CategoryTheory.Idempotents

namespace CategoryTheory.CentralCommAlgebra

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] (𝔸 : CentralCommAlgebra D)

namespace TargetData

variable {𝔸} {m : MonoidalCategory (Mod D 𝔸.obj.1)} (t : 𝔸.TargetData m)

/-- The forgetful functor `Mod D A ⥤ D` is lax monoidal, with the `μ` and `ε` of `t`. -/
@[instance_reducible]
def laxMonoidal : (Mod.forget (D := D) 𝔸.obj.1).LaxMonoidal :=
  ⟨t.eps, t.mu, t.μ_natural_left, t.μ_natural_right, t.associativity, t.left_unitality,
    t.right_unitality⟩

/-- The tensor object is the pack's coequalizer of the pair of (68), under any instance. -/
def isoCoequalizer (M₁ M₂ : Mod D 𝔸.obj.1) [HasCoequalizer (𝔸.pairL M₁ M₂) (𝔸.pairR M₁ M₂)] :
    (M₁ ⊗ M₂).X ≅ coequalizer (𝔸.pairL M₁ M₂) (𝔸.pairR M₁ M₂) :=
  IsColimit.coconePointUniqueUpToIso (t.isColimit M₁ M₂) (colimit.isColimit _)

/-- The isomorphism `isoCoequalizer` carries `μ` to the coequalizer projection. -/
theorem μ_isoCoequalizer (M₁ M₂ : Mod D 𝔸.obj.1)
    [HasCoequalizer (𝔸.pairL M₁ M₂) (𝔸.pairR M₁ M₂)] :
    t.mu M₁ M₂ ≫ (t.isoCoequalizer M₁ M₂).hom = coequalizer.π _ _ :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (t.isColimit M₁ M₂) (colimit.isColimit _)
    WalkingParallelPair.one

/-- If the pair of (68) has a split coequalizer, then `μ` is a split epimorphism. -/
theorem isSplitEpi_μ (M₁ M₂ : Mod D 𝔸.obj.1)
    (h : HasSplitCoequalizer (𝔸.pairL M₁ M₂) (𝔸.pairR M₁ M₂)) : IsSplitEpi (t.mu M₁ M₂) :=
  isSplitEpi_of_isColimit_cofork (t.isColimit M₁ M₂) h

/-- A split epimorphism stays split after whiskering on the right. -/
theorem isSplitEpi_whiskerRight {X Y : D} (f : X ⟶ Y) [IsSplitEpi f] (Z : D) :
    IsSplitEpi (f ▷ Z) :=
  ⟨⟨section_ f ▷ Z, by rw [← comp_whiskerRight, IsSplitEpi.id, id_whiskerRight]⟩⟩

/-- A split epimorphism stays split after whiskering on the left. -/
theorem isSplitEpi_whiskerLeft {X Y : D} (f : X ⟶ Y) [IsSplitEpi f] (Z : D) :
    IsSplitEpi (Z ◁ f) :=
  ⟨⟨Z ◁ section_ f, by rw [← MonoidalCategory.whiskerLeft_comp, IsSplitEpi.id,
    MonoidalCategory.whiskerLeft_id]⟩⟩

/-- PIN (whiskers): once `μ M P` is split epi, `(f ▷ P).hom` is the unique map `g` with
`μ M P ≫ g = f ▷ P ≫ μ N P`. -/
theorem whiskerRight_hom_eq {M N : Mod D 𝔸.obj.1} (f : M ⟶ N) (P : Mod D 𝔸.obj.1)
    [IsSplitEpi (t.mu M P)] (g : (M ⊗ P).X ⟶ (N ⊗ P).X)
    (hg : t.mu M P ≫ g = f.hom ▷ P.X ≫ t.mu N P) : g = (f ▷ P).hom := by
  rw [← cancel_epi (t.mu M P), hg, t.μ_natural_left]

/-- PIN (associator): once the `μ` are split epis, `(α_ M₁ M₂ M₃).hom.hom` is the unique map `φ`
satisfying the lax associativity equation. So a structure with `TargetData` has no room for a
twist of its associator that `μ` does not account for. -/
theorem associator_hom_eq (M₁ M₂ M₃ : Mod D 𝔸.obj.1) [IsSplitEpi (t.mu M₁ M₂)]
    [IsSplitEpi (t.mu (M₁ ⊗ M₂) M₃)] (φ : ((M₁ ⊗ M₂) ⊗ M₃).X ⟶ (M₁ ⊗ (M₂ ⊗ M₃)).X)
    (hφ : t.mu M₁ M₂ ▷ M₃.X ≫ t.mu (M₁ ⊗ M₂) M₃ ≫ φ =
      (α_ M₁.X M₂.X M₃.X).hom ≫ M₁.X ◁ t.mu M₂ M₃ ≫ t.mu M₁ (M₂ ⊗ M₃)) :
    φ = (α_ M₁ M₂ M₃).hom.hom := by
  have := isSplitEpi_whiskerRight (t.mu M₁ M₂) M₃.X
  rw [← cancel_epi (t.mu M₁ M₂ ▷ M₃.X ≫ t.mu (M₁ ⊗ M₂) M₃), Category.assoc, hφ, Category.assoc,
    t.associativity]

/-- PIN (action): once `A ◁ μ` is epi (e.g. `μ` split epi), the `A`-action on the tensor object
is the unique one making `μ` linear for the action through `M₁`. -/
theorem smul_eq (M₁ M₂ : Mod D 𝔸.obj.1) [IsSplitEpi (t.mu M₁ M₂)]
    (a : 𝔸.obj.1 ⊗ (M₁ ⊗ M₂).X ⟶ (M₁ ⊗ M₂).X)
    (ha : 𝔸.obj.1 ◁ t.mu M₁ M₂ ≫ a =
      (α_ _ _ _).inv ≫ ModObj.smul (M := 𝔸.obj.1) (X := M₁.X) ▷ M₂.X ≫ t.mu M₁ M₂) :
    a = ModObj.smul (M := 𝔸.obj.1) (X := (M₁ ⊗ M₂).X) := by
  have := isSplitEpi_whiskerLeft (t.mu M₁ M₂) 𝔸.obj.1
  rw [← cancel_epi (𝔸.obj.1 ◁ t.mu M₁ M₂), ha, t.smul_μ]

end TargetData

namespace TargetData

variable {𝔸} {m : MonoidalCategory (Mod D 𝔸.obj.1)}

/-- THE PRINTED FORM, as data: for any `t : TargetData 𝔸 m`, `x ⊗ a ↦ μ(x) a` is a coequalizer
of the printed pair of `(M₁ ⊗ M₂) ⊗_{A⊗A} A` (`printedIsColimit`; no choice).
See more: DGNO, On braided fusion categories I, §4.2.4, formula (68). -/
def isColimitPrinted (t : 𝔸.TargetData m) (M₁ M₂ : Mod D 𝔸.obj.1) :
    IsColimit (Cofork.ofπ (𝔸.printedπ (t.mu M₁ M₂))
      (printed_condition (t.mu M₁ M₂) (t.smul_μ M₁ M₂) (t.condition M₁ M₂))) :=
  𝔸.printedIsColimit (t.mu M₁ M₂) (t.smul_μ M₁ M₂) (t.condition M₁ M₂) (t.isColimit M₁ M₂)

/-- Every `TargetData` satisfies `PrintedAgreement`: the relative tensor product `M₁ ⊗_A M₂`
used here agrees with the form `(M₁ ⊗ M₂) ⊗_{A⊗A} A` of the source.
See more: DGNO, On braided fusion categories I, §4.2.4, formula (68). -/
theorem printedAgreement (t : 𝔸.TargetData m) : 𝔸.PrintedAgreement t := fun M₁ M₂ =>
  ⟨printed_condition (t.mu M₁ M₂) (t.smul_μ M₁ M₂) (t.condition M₁ M₂),
    ⟨t.isColimitPrinted M₁ M₂⟩⟩

end TargetData

namespace TargetData

variable {𝔸} {m : MonoidalCategory (Mod D 𝔸.obj.1)}

/-- Where the two maps of the pair agree (e.g. `G = 1`), each `μ` of any `TargetData` is
invertible: a coequalizer of a pair of equal maps.
See more: DGNO, On braided fusion categories I, §4.2.4, formula (68). -/
theorem isIso_mu_of_pair_eq (t : 𝔸.TargetData m) {M N : Mod D 𝔸.obj.1}
    (h : 𝔸.pairL M N = 𝔸.pairR M N) : IsIso (t.mu M N) :=
  isIso_colimit_cocone_parallelPair_of_eq h (t.isColimit M N)

/-- Where `η` is invertible (e.g. `G = 1`), `ε` of any `TargetData` is invertible
(`ε = η ≫ unitIso`).
See more: DGNO, On braided fusion categories I, §4.2.4, formula (68). -/
theorem isIso_eps_of_isIso_one (t : 𝔸.TargetData m) [IsIso η[𝔸.obj.1]] : IsIso t.eps := by
  have : IsIso t.unitIso.hom.hom := ⟨⟨t.unitIso.inv.hom, congrArg Mod.Hom.hom t.unitIso.hom_inv_id,
    congrArg Mod.Hom.hom t.unitIso.inv_hom_id⟩⟩
  rw [← t.one_unitIso]
  exact IsIso.comp_isIso' ‹IsIso η[𝔸.obj.1]› this

/-- Where the two maps of the pair agree and `η` is invertible (`G = 1`), `TargetData` makes the
forgetful functor STRONG monoidal: `m` is then, through `forget`, the tensor product of `D`, so an
`ω`-twisted associator, `ω` not a coboundary (not proved here), on the tensor objects of `D` has no
`TargetData` (not proved here).
See more: DGNO, On braided fusion categories I, §4.2.4, formula (68). -/
@[instance_reducible]
def forgetMonoidalOfPairEq (t : 𝔸.TargetData m) [IsIso η[𝔸.obj.1]]
    (h : ∀ M N : Mod D 𝔸.obj.1, 𝔸.pairL M N = 𝔸.pairR M N) :
    (Mod.forget (D := D) 𝔸.obj.1).Monoidal :=
  letI := t.laxMonoidal
  haveI : IsIso (Functor.LaxMonoidal.ε (Mod.forget (D := D) 𝔸.obj.1)) :=
    t.isIso_eps_of_isIso_one
  haveI : ∀ M N, IsIso (Functor.LaxMonoidal.μ (Mod.forget (D := D) 𝔸.obj.1) M N) :=
    fun M N => t.isIso_mu_of_pair_eq (h M N)
  Functor.Monoidal.ofLaxMonoidal _

end TargetData

section Comparison

open FreeModules FiberComparison

variable {𝔸} [MonoidalCategory (Mod D 𝔸.obj.1)] [(toMod 𝔸).Monoidal]

/-- THE COMPARISON, generic form: if `toMod` is strong monoidal and every module is a retract of
a free one (both as data), the forgetful functor has `TargetData`, given `FreeFacts`.
See more: DGNO, On braided fusion categories I, §4.2.4, formula (68). -/
def targetDataOfToMod (hF : 𝔸.FreeFacts) (R : ∀ M, Retraction (toMod 𝔸) M) :
    𝔸.TargetData ‹_› where
  mu := mu (toMod 𝔸) R 𝔸.nu
  eps := 𝔸.unitMap ≫ (Functor.OplaxMonoidal.η (toMod 𝔸)).hom
  μ_natural_left f P := by
    have h := mu_natural (R := R) (𝔸.nu_natural hF) f (𝟙 P)
    rw [Mod.id_hom', MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_id] at h
    exact h
  μ_natural_right P f := by
    have h := mu_natural (R := R) (𝔸.nu_natural hF) (𝟙 P) f
    rw [Mod.id_hom', MonoidalCategory.id_tensorHom, MonoidalCategory.id_tensorHom] at h
    exact h
  associativity := mu_assoc (𝔸.nu_natural hF) hF.nu_assoc
  left_unitality := mu_left_unitality (𝔸.nu_natural hF) _ hF.nu_leftUnit
  right_unitality := mu_right_unitality (𝔸.nu_natural hF) _ hF.nu_rightUnit
  unitIso := 𝔸.regularIsoFree ≪≫ (Functor.Monoidal.εIso (toMod 𝔸)).symm
  one_unitIso := by
    change η[𝔸.obj.1] ≫ (ρ_ 𝔸.obj.1).inv ≫ (Functor.OplaxMonoidal.η (toMod 𝔸)).hom =
      ((λ_ (𝟙_ D)).inv ≫ η[𝔸.obj.1] ▷ 𝟙_ D) ≫ (Functor.OplaxMonoidal.η (toMod 𝔸)).hom
    have h : η[𝔸.obj.1] ≫ (ρ_ 𝔸.obj.1).inv = (λ_ (𝟙_ D)).inv ≫ η[𝔸.obj.1] ▷ 𝟙_ D := by
      monoidal
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (Functor.OplaxMonoidal.η (toMod 𝔸)).hom) h)
  condition M N := (mu_isSplitCoequalizer (𝔸.nu_natural hF) 𝔸.pairL 𝔸.pairR
    (𝔸.pairL_natural) (𝔸.pairR_natural) 𝔸.nu_isSplitCoequalizer M N).condition
  isColimit M N := (mu_isSplitCoequalizer (𝔸.nu_natural hF) 𝔸.pairL 𝔸.pairR
    (𝔸.pairL_natural) (𝔸.pairR_natural) 𝔸.nu_isSplitCoequalizer M N).isCoequalizer
  smul_μ := mu_smul (𝔸.nu_natural hF) hF.smul_nu

end Comparison

section RoadB

open FreeModules

variable {𝔸}

/-- THE STOP: for an equivalence `e : Karoubi (FreeModules 𝔸) ≌ Mod D A` and its pin
`φ : toKaroubi ⋙ e.functor ≅ toMod` GIVEN AS DATA, the transported tensor product on `Mod D A`
is (68) in the coequalizer form (the printed form: `TargetData.printedAgreement`): `TargetData` of
`Monoidal.transport e`. No choice is made of `φ`.
See more: DGNO, On braided fusion categories I, §4.2.4, formula (68). -/
def roadB_comparison (e : Karoubi (FreeModules 𝔸) ≌ Mod D 𝔸.obj.1)
    (φ : toKaroubi _ ⋙ e.functor ≅ toMod 𝔸) : 𝔸.TargetData (Monoidal.transport e) :=
  letI := Monoidal.transport e
  letI := toModMonoidal e φ
  targetDataOfToMod 𝔸.freeFacts (karoubiRetraction e φ)

/-- Given that modules are retracts of free ones (a `Prop`, used only for essential
surjectivity), the equivalence `fiberEquivOfRetract` with its named pin
`fiberEquivOfRetractIso` has `TargetData`.
See more: DGNO, On braided fusion categories I, §4.2.4, formula (68). -/
def targetDataOfRetract [IsIdempotentComplete D] (hr : RetractFree 𝔸) :
    𝔸.TargetData (Monoidal.transport (fiberEquivOfRetract (Mod.isIdempotentComplete_of _) hr)) :=
  roadB_comparison _ (fiberEquivOfRetractIso _ hr)

end RoadB

section Unit

variable (D)

/-- At `A = 𝟙`, the evident structure (that of `D`) has `TargetData`, with `μ = 𝟙`, `ε = 𝟙`.
See more: DGNO, On braided fusion categories I, §4.2.4, formula (68). -/
def evidentTargetData : (unitAlgebra D).TargetData (evidentMonoidal (D := D)) where
  mu _ _ := 𝟙 _
  eps := 𝟙 _
  μ_natural_left _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  μ_natural_right _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  associativity M₁ M₂ M₃ := by
    change 𝟙 (M₁.X ⊗ M₂.X) ▷ M₃.X ≫ 𝟙 _ ≫ (α_ M₁.X M₂.X M₃.X).hom =
      (α_ M₁.X M₂.X M₃.X).hom ≫ M₁.X ◁ 𝟙 (M₂.X ⊗ M₃.X) ≫ 𝟙 _
    monoidal
  left_unitality M := by
    change (λ_ M.X).hom = 𝟙 (𝟙_ D) ▷ M.X ≫ 𝟙 _ ≫ (λ_ M.X).hom
    monoidal
  right_unitality M := by
    change (ρ_ M.X).hom = M.X ◁ 𝟙 (𝟙_ D) ≫ 𝟙 _ ≫ (ρ_ M.X).hom
    monoidal
  unitIso := unitIsoOf (Iso.refl _)
  one_unitIso := Category.comp_id _
  condition M₁ M₂ := by rw [unitAlgebra_pair_eq]
  isColimit M₁ M₂ :=
    (isSplitCoequalizerOfEq (unitAlgebra_pair_eq M₁ M₂) _
      (unitAlgebra_pairR_split M₁ M₂)).isCoequalizer
  smul_μ M₁ M₂ := by
    rw [unitAlgebra_smul_eq M₁]
    change 𝟙_ D ◁ 𝟙 (M₁.X ⊗ M₂.X) ≫ (λ_ (M₁.X ⊗ M₂.X)).hom =
      (α_ (𝟙_ D) M₁.X M₂.X).inv ≫ (λ_ M₁.X).hom ▷ M₂.X ≫ 𝟙 _
    monoidal

variable {D}

/-- At `A = 𝟙`, `η = 𝟙` is invertible.
See more: DGNO, On braided fusion categories I, §4.2.4, formula (68). -/
instance isIso_one_unitAlgebra : IsIso η[(unitAlgebra D).obj.1] :=
  inferInstanceAs (IsIso (𝟙 (𝟙_ D)))

/-- At `A = 𝟙` (`G = 1`), ANY `TargetData` makes the forgetful functor `(Mod D 𝟙, m) ⥤ D`
strong monoidal (`forgetMonoidalOfPairEq`).
See more: DGNO, On braided fusion categories I, §4.2.4, formula (68). -/
@[instance_reducible]
def TargetData.forgetMonoidalOfUnit {m : MonoidalCategory (Mod D (unitAlgebra D).obj.1)}
    (t : (unitAlgebra D).TargetData m) : (Mod.forget (D := D) (unitAlgebra D).obj.1).Monoidal :=
  t.forgetMonoidalOfPairEq unitAlgebra_pair_eq

end Unit

end CategoryTheory.CentralCommAlgebra

namespace CategoryTheory.CentralFunctor

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] (T : CentralFunctor (Rep.FinDim k G) D)

/-- The pair of `TargetData` is the pack's pair, on the nose (first map).
See more: DGNO, On braided fusion categories I, §4.2.4, formula (68). -/
theorem pairL_eq (M₁ M₂ : T.DeEquivariantization) : (𝔸 T).pairL M₁ M₂ = T.pairL M₁ M₂ := rfl

/-- The pair of `TargetData` is the pack's pair, on the nose (second map).
See more: DGNO, On braided fusion categories I, §4.2.4, formula (68). -/
theorem pairR_eq (M₁ M₂ : T.DeEquivariantization) : (𝔸 T).pairR M₁ M₂ = T.pairR M₁ M₂ := rfl

/-- Under the pin `IsFiberEquiv` (a `Prop`), the transported structure has `TargetData`: a `Prop`
from a `Prop`, no data taken from the `Nonempty`.
See more: DGNO, On braided fusion categories I, §4.2.4, formula (68). -/
theorem nonempty_targetData_of_isFiberEquiv (e : T.FiberCategory ≌ T.DeEquivariantization)
    (he : T.IsFiberEquiv e) : Nonempty ((𝔸 T).TargetData (Monoidal.transport e)) :=
  he.elim fun φ => ⟨CentralCommAlgebra.roadB_comparison e φ⟩

/-- The monoidal structure `deEquivMonoidal T` on `D_G = Mod D A` (transported along
`fiberEquiv T`) has `TargetData`: `forget` lax monoidal, each `μ M₁ M₂` a coequalizer of
`(M₁ ⊗ A) ⊗ M₂ ⇉ M₁ ⊗ M₂`, `ε = η` up to `A ≅ 𝟙`, and `A` acting through `M₁`. Built from
`fiberEquivIso T` as explicit data, not as an existence statement. The choices beneath
`deEquivMonoidal` (the inverses of two `asEquivalence`s: see the module header) are determined
by these data: `isColimit`, `whiskerRight_hom_eq`, `associator_hom_eq`, `smul_eq`.
See more: DGNO, On braided fusion categories I, §4.2.4, formula (68). -/
def deEquivTargetData [IsIdempotentComplete D] : (𝔸 T).TargetData (deEquivMonoidal T) :=
  CentralCommAlgebra.roadB_comparison (fiberEquiv T) (fiberEquivIso T)

/-- For `deEquivMonoidal T`, `M₁ ⊗_A M₂` with `x ⊗ a ↦ μ(x) a` is the form
`(M₁ ⊗ M₂) ⊗_{A⊗A} A` of the source, a coequalizer of the corresponding pair.
See more: DGNO, On braided fusion categories I, §4.2.4, formula (68). -/
theorem deEquivPrintedAgreement [IsIdempotentComplete D] :
    (𝔸 T).PrintedAgreement (deEquivTargetData T) :=
  (deEquivTargetData T).printedAgreement

/-- The tensor object of `deEquivMonoidal T` is the pack's `relativeTensor` (68), under the
pair's coequalizer `hasCoequalizer_pair` (Karoubian `D`, Proposition 2.53).
See more: DGNO, On braided fusion categories I, §4.2.4, formula (68). -/
def deEquivTensorIso [IsIdempotentComplete D] (M₁ M₂ : Mod D (𝔸 T).obj.1) :
    letI : MonoidalCategory (Mod D (𝔸 T).obj.1) := deEquivMonoidal T
    (M₁ ⊗ M₂).X ≅ @relativeTensor _ _ _ _ _ _ _ _ T M₁ M₂ (T.hasCoequalizer_pair M₁ M₂) :=
  @CentralCommAlgebra.TargetData.isoCoequalizer D _ _ (𝔸 T) (deEquivMonoidal T)
    (deEquivTargetData T) M₁ M₂ (T.hasCoequalizer_pair M₁ M₂)

/-- On free modules: `(A ⊗ X) ⊗_A (A ⊗ Y) ≅ A ⊗ (X ⊗ Y)` for `deEquivMonoidal T`, as data (the
`μ` of `toMod`, strong monoidal through the pin `fiberEquivIso T`).
See more: DGNO, On braided fusion categories I, §4.2.4, formula (68). -/
def deEquivTensorFreeIso [IsIdempotentComplete D] (X Y : FreeModules (𝔸 T)) :
    letI : MonoidalCategory (Mod D (𝔸 T).obj.1) := deEquivMonoidal T
    (FreeModules.toMod (𝔸 T)).obj X ⊗ (FreeModules.toMod (𝔸 T)).obj Y ≅
      (FreeModules.toMod (𝔸 T)).obj (X ⊗ Y) :=
  letI : MonoidalCategory (Mod D (𝔸 T).obj.1) := Monoidal.transport (fiberEquiv T)
  letI := CentralCommAlgebra.toModMonoidal (fiberEquiv T) (fiberEquivIso T)
  Functor.Monoidal.μIso (FreeModules.toMod (𝔸 T)) X Y

/-- `A ⊗_A A ≅ A` for `deEquivMonoidal T`, through `unitIso` of `deEquivTargetData T` and `λ`.
See more: DGNO, On braided fusion categories I, §4.2.4, formula (68). -/
def deEquivRegularTensorIso [IsIdempotentComplete D] :
    letI : MonoidalCategory (Mod D (𝔸 T).obj.1) := deEquivMonoidal T
    (Mod.regular (𝔸 T).obj.1 ⊗ Mod.regular (𝔸 T).obj.1).X ≅ T.algebra :=
  letI : MonoidalCategory (Mod D (𝔸 T).obj.1) := deEquivMonoidal T
  (Mod.forget (D := D) (𝔸 T).obj.1).mapIso
    (whiskerRightIso (deEquivTargetData T).unitIso _ ≪≫ λ_ _)

/-- THE CASE AT `G = 1`: `A = T(Fun(1))` has `η` invertible and the two maps of the pair agree, so
`deEquivTargetData T` makes `forget : (D_G, deEquivMonoidal T) ⥤ D` STRONG monoidal.
See more: DGNO, On braided fusion categories I, §4.2.4, formula (68). -/
@[instance_reducible]
def deEquivForgetMonoidalTrivial {k : Type u} [Field k]
    (T : CentralFunctor (Rep.FinDim k PUnit.{u + 1}) D) [IsIdempotentComplete D] :
    letI : MonoidalCategory (Mod D (𝔸 T).obj.1) := deEquivMonoidal T
    (Mod.forget (D := D) (𝔸 T).obj.1).Monoidal :=
  haveI : IsIso η[(𝔸 T).obj.1] := (inferInstance : IsIso η[T.algebra])
  (deEquivTargetData T).forgetMonoidalOfPairEq fun M N => T.trivial_pair_eq M N

end CategoryTheory.CentralFunctor

import Canon.AlgebraicGeometry.DModule.Loose
import Mathlib.Algebra.Category.Grp.EnoughInjectives
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.RingTheory.Flat.Basic

open CategoryTheory Limits MonoidalCategory Abelian AlgebraicGeometry

universe u

namespace AlgebraicGeometry.LooseSanity

/-- On `Spec R` every quasi-coherent O-module (an `R`-module) is loose, since
`H^a(Spec R, -) = Ext^a_R(R, -)` vanishes for `a > 0`.
Catalogue: rt-def-loose-o-module-smooth-stack. -/
theorem isLoose_moduleCat {R : Type u} [CommRing R] (M : ModuleCat.{u} R) :
    letI := hasExt_of_enoughProjectives.{u} (ModuleCat.{u} R)
    MonoidalCategory.IsLoose M := by
  let := hasExt_of_enoughProjectives.{u} (ModuleCat.{u} R)
  intro P _ a ha
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
  have : Projective (𝟙_ (ModuleCat.{u} R)) :=
    ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of R R)
  exact Ext.subsingleton_of_projective _ _ n

/-- Agreement: an `R`-module is flat in the monoidal sense iff it is `Module.Flat`.
Catalogue: rt-def-loose-o-module-smooth-stack. -/
theorem isFlat_moduleCat_iff {R : Type u} [CommRing R] (M : Type u) [AddCommGroup M]
    [Module R M] : MonoidalCategory.IsFlat (ModuleCat.of R M) ↔ Module.Flat R M := by
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  constructor
  · intro h N N' _ _ _ _ f hf
    have : (tensorLeft (ModuleCat.of R M)).PreservesMonomorphisms := h
    have : Mono (ModuleCat.ofHom f) := (ModuleCat.mono_iff_injective _).mpr hf
    exact (ModuleCat.mono_iff_injective _).mp
      ((tensorLeft (ModuleCat.of R M)).map_mono (ModuleCat.ofHom f))
  · intro h
    refine ⟨fun {X Y} f hf => ?_⟩
    rw [ModuleCat.mono_iff_injective] at hf ⊢
    exact h f.hom hf

/-- Characterisation: a complex is loose iff its shift `F[n]` is.
Catalogue: rt-def-loose-o-module-smooth-stack. -/
theorem isLooseComplex_shift_iff {C : Type u} [Category.{u} C] [MonoidalCategory C] [Abelian C]
    [MonoidalPreadditive C] [HasExt.{u} C] (F : GradedObject ℤ C) (n : ℤ) :
    MonoidalCategory.IsLooseComplex (fun i => F (i + n)) ↔ MonoidalCategory.IsLooseComplex F := by
  constructor
  · intro h i
    simpa using h (i - n)
  · intro h i
    exact h (i + n)

/-- The unit `O_Y` is flat (`O_Y ⊗ -` is isomorphic to the identity). -/
theorem isFlat_unit {C : Type*} [Category C] [MonoidalCategory C] :
    MonoidalCategory.IsFlat (𝟙_ C) :=
  (Functor.PreservesMonomorphisms.iso_iff (leftUnitorNatIso C)).mpr inferInstance

/-- Characterisation: a loose O-module is `Γ`-acyclic, `H^a(Y, F) = Ext^a(O_Y, F) = 0` for
`a > 0` (take the flat `P = O_Y` and `O_Y ⊗ F ≅ F`).
Catalogue: rt-def-loose-o-module-smooth-stack. -/
theorem subsingleton_ext_unit_of_isLoose {C : Type u} [Category.{u} C] [MonoidalCategory C]
    [Abelian C] [MonoidalPreadditive C] [HasExt.{u} C] {F : C} (h : MonoidalCategory.IsLoose F)
    (a : ℕ) (ha : 0 < a) : Subsingleton (Ext.{u} (𝟙_ C) F a) := by
  have := h (𝟙_ C) isFlat_unit a ha
  refine ⟨fun e e' => ?_⟩
  have key : ∀ x : Ext.{u} (𝟙_ C) F a, x = (x.comp (Ext.mk₀ (λ_ F).inv) (add_zero a)).comp
      (Ext.mk₀ (λ_ F).hom) (add_zero a) := fun x => by
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Ext.comp_mk₀_id]
  rw [key e, key e', Subsingleton.elim (e.comp (Ext.mk₀ (λ_ F).inv) (add_zero a))]

/-- Degenerate case: the zero O-module is loose, since `P ⊗ 0 = 0` (`⊗` is biadditive) and
`Ext^a(O_Y, 0) = 0`.
Catalogue: rt-def-loose-o-module-smooth-stack. -/
theorem isLoose_of_isZero {C : Type u} [Category.{u} C] [MonoidalCategory C] [Abelian C]
    [MonoidalPreadditive C] [HasExt.{u} C] {F : C} (hF : IsZero F) :
    MonoidalCategory.IsLoose F := by
  intro P _ a ha
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
  have hZ : IsZero (P ⊗ F) := (tensorLeft P).map_isZero hF
  have : Injective (P ⊗ F) := Injective.of_iso hZ.isoZero.symm inferInstance
  exact Ext.subsingleton_of_injective _ _ n

/-- Degenerate case: a zero object has quasi-compact support (it vanishes off every `Y`).
Catalogue: rt-def-quasi-compact-support-o-d-complexes. -/
theorem hasQuasiCompactSupport_of_isZero {C : Type*} [Category C] [Preadditive C]
    (S : SupportDatum C) {F : C} (hF : IsZero F) : S.HasQuasiCompactSupport F :=
  ⟨Classical.arbitrary _, (S.restrictCompl _).map_isZero hF⟩

/-- Characterisation: `C_c` is closed under binary direct sums; `F ⊞ G` vanishes off `Y₁ ∪ Y₂`
when `F` vanishes off `Y₁` and `G` off `Y₂`.
Catalogue: rt-def-quasi-compact-support-o-d-complexes. -/
theorem hasQuasiCompactSupport_biprod {C : Type*} [Category C] [Preadditive C]
    [HasBinaryBiproducts C] (S : SupportDatum C) {F G : C} (hF : S.HasQuasiCompactSupport F)
    (hG : S.HasQuasiCompactSupport G) : S.HasQuasiCompactSupport (F ⊞ G) := by
  obtain ⟨Y₁, h₁⟩ := hF
  obtain ⟨Y₂, h₂⟩ := hG
  obtain ⟨Y, hY₁, hY₂⟩ : ∃ Y, Y₁ ≤ Y ∧ Y₂ ≤ Y := directed_of (· ≤ ·) Y₁ Y₂
  refine ⟨Y, ?_⟩
  have hF' := S.vanish_mono F hY₁ h₁
  have hG' := S.vanish_mono G hY₂ h₂
  rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id, ← biprod.total, Functor.map_add,
    Functor.map_comp, Functor.map_comp, hF'.eq_zero_of_tgt ((S.restrictCompl Y).map biprod.fst),
    hG'.eq_zero_of_tgt ((S.restrictCompl Y).map biprod.snd), zero_comp, zero_comp, add_zero]

/-- A constant functor at a zero object is additive. -/
theorem additive_const_of_isZero {C D : Type*} [Category C] [Category D] [Preadditive C]
    [Preadditive D] {Z : D} (hZ : IsZero Z) : ((Functor.const C).obj Z).Additive :=
  ⟨fun {_ _ _ _} => hZ.eq_of_src _ _⟩

/-- Families of abelian groups form a preadditive category (pointwise addition). -/
instance piPreadditive (I : Type) : Preadditive (I → AddCommGrpCat.{0}) where
  homGroup X Y := inferInstanceAs (AddCommGroup (∀ i, X i ⟶ Y i))
  add_comp P Q R f f' g := funext fun i => Preadditive.add_comp (P i) (Q i) (R i) (f i) (f' i) (g i)
  comp_add P Q R f g g' := funext fun i => Preadditive.comp_add (P i) (Q i) (R i) (f i) (g i) (g' i)

/-- A family of zero abelian groups is a zero object of the product category. -/
theorem isZero_pi_of {I : Type} {X : I → AddCommGrpCat.{0}} (h : ∀ i, IsZero (X i)) :
    IsZero (C := I → AddCommGrpCat.{0}) X :=
  ⟨fun Y => ⟨⟨⟨fun i => (h i).to_ (Y i)⟩, fun _ => Pi.ext (w := fun i => (h i).eq_of_src _ _)⟩⟩,
    fun Y => ⟨⟨⟨fun i => (h i).from_ (Y i)⟩, fun _ => Pi.ext (w := fun i => (h i).eq_of_tgt _ _)⟩⟩⟩

/-- Each member of a zero object of the product category is zero. -/
theorem isZero_pi_apply {I : Type} {X : I → AddCommGrpCat.{0}}
    (h : IsZero (C := I → AddCommGrpCat.{0}) X) (i : I) : IsZero (X i) := by
  rw [IsZero.iff_id_eq_zero]
  exact congrFun (h.eq_of_src (𝟙 X) (fun j => 0)) i

/-- The discrete ind-scheme `ℕ = colim {0, …, n}`: `O^!`-modules are families of abelian groups,
`Y_n = {0, …, n}`, and restriction to `X ∖ Y_n = {k > n}`. -/
def natSupport : SupportDatum.{0} (ℕ → AddCommGrpCat.{0}) where
  ClosedSubscheme := ℕ
  Compl n := {k : ℕ // n < k} → AddCommGrpCat.{0}
  restrictCompl n := Pi.comap (fun _ : ℕ => AddCommGrpCat.{0}) (Subtype.val : {k // n < k} → ℕ)
  restrictCompl_additive _ := ⟨fun {_ _ _ _} => rfl⟩
  vanish_mono := fun {n _} _ hnn' hF => isZero_pi_of fun k =>
    isZero_pi_apply (I := {k : ℕ // n < k}) hF ⟨k.1, lt_of_le_of_lt hnn' k.2⟩

/-- `F_i`: the group `ℤ` at the points `k ≤ i` of `ℕ`, zero elsewhere. -/
def natFamily : GradedObject ℤ (ℕ → AddCommGrpCat.{0}) :=
  fun i k => AddCommGrpCat.of (ZMod (if k ≤ i.toNat then 0 else 1))

/-- Each `F_i` has quasi-compact support (it vanishes off `Y_i`).
Catalogue: rt-def-quasi-compact-support-o-d-complexes. -/
theorem natFamily_hasQuasiCompactSupport (i : ℤ) :
    natSupport.HasQuasiCompactSupport (natFamily i) :=
  ⟨i.toNat, isZero_pi_of fun k => by
    have hk : ¬ (k.1 ≤ i.toNat) := by have := k.2; omega
    show IsZero (AddCommGrpCat.of (ZMod (if k.1 ≤ i.toNat then 0 else 1)))
    rw [if_neg hk]
    exact @AddCommGrpCat.isZero_of_subsingleton _ (inferInstanceAs (Subsingleton (Fin 1)))⟩

/-- Non-instance: the complex `(F_i)_i` has no quasi-compact support, though every term has.
Catalogue: rt-def-quasi-compact-support-o-d-complexes. -/
theorem natFamily_not_hasQuasiCompactSupportGraded :
    ¬ natSupport.HasQuasiCompactSupportGraded natFamily := by
  rintro ⟨n, hn⟩
  change ℕ at n
  have h := isZero_pi_apply (hn ((n + 1 : ℕ) : ℤ)) ⟨n + 1, Nat.lt_succ_self n⟩
  change IsZero (AddCommGrpCat.of (ZMod (if n + 1 ≤ ((n + 1 : ℕ) : ℤ).toNat then 0 else 1))) at h
  have hle : n + 1 ≤ ((n + 1 : ℕ) : ℤ).toNat := by omega
  rw [if_pos hle] at h
  exact absurd (@Subsingleton.elim ℤ (AddCommGrpCat.subsingleton_of_isZero h) 0 1) (by decide)

/-- `X` with closed subschemes `∅` (`false`, complement `X`) and `X` (`true`, complement `∅`);
`O^p`-modules act trivially and `Γ(X, -)` is the identity. -/
def pointDatum : LooseDatum.{0} AddCommGrpCat.{0} where
  ClosedSubscheme := Bool
  Compl _ := AddCommGrpCat.{0}
  restrictCompl b :=
    bif b then (Functor.const AddCommGrpCat.{0}).obj (AddCommGrpCat.of PUnit.{1}) else 𝟭 _
  restrictCompl_additive b := by
    cases b
    · exact inferInstanceAs (𝟭 AddCommGrpCat.{0}).Additive
    · exact additive_const_of_isZero (AddCommGrpCat.isZero_of_subsingleton _)
  vanish_mono := fun {b b'} _ hb hF => by
    cases b <;> cases b'
    · exact hF
    · show IsZero (AddCommGrpCat.of PUnit.{1})
      exact AddCommGrpCat.isZero_of_subsingleton _
    · exact absurd hb (by decide)
    · exact hF
  OP _ := AddCommGrpCat.{0}
  tensor _ := (Functor.const AddCommGrpCat.{0}).obj (𝟭 AddCommGrpCat.{0})
  tensor_additive _ _ := inferInstanceAs (𝟭 AddCommGrpCat.{0}).Additive
  sections := 𝟭 _

/-- The injective `O^!`-module `ℚ` is loose when `X` is a closed subscheme of itself.
Catalogue: rt-def-loose-o-module-loose-complex. -/
theorem pointDatum_isLoose_rat : pointDatum.IsLoose (AddCommGrpCat.of ℚ) := by
  refine ⟨⟨true, ?_⟩, fun Y _ P _ a ha => ?_⟩
  · show IsZero (AddCommGrpCat.of PUnit.{1})
    exact AddCommGrpCat.isZero_of_subsingleton _
  · obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
    show IsZero (((𝟭 AddCommGrpCat.{0}).rightDerived (n + 1)).obj (AddCommGrpCat.of ℚ))
    exact Functor.isZero_rightDerived_obj_injective_succ _ n _

/-- `X` whose only listed closed subscheme is `∅` (restriction to the complement is the
identity); `O^p`-modules act trivially and `Γ(X, -)` is the identity. -/
def emptyDatum : LooseDatum.{0} AddCommGrpCat.{0} where
  ClosedSubscheme := PUnit.{1}
  Compl _ := AddCommGrpCat.{0}
  restrictCompl _ := 𝟭 _
  vanish_mono := fun _ _ hF => hF
  OP _ := AddCommGrpCat.{0}
  tensor _ := (Functor.const AddCommGrpCat.{0}).obj (𝟭 AddCommGrpCat.{0})
  tensor_additive _ _ := inferInstanceAs (𝟭 AddCommGrpCat.{0}).Additive
  sections := 𝟭 _

/-- Non-instance: `ℤ`, supported on no closed subscheme, is not loose (though every vanishing
condition holds vacuously).
Catalogue: rt-def-loose-o-module-loose-complex. -/
theorem emptyDatum_not_isLoose_int : ¬ emptyDatum.IsLoose (AddCommGrpCat.of ℤ) := by
  rintro ⟨⟨_, h⟩, -⟩
  exact absurd (@Subsingleton.elim ℤ (AddCommGrpCat.subsingleton_of_isZero h) 0 1) (by decide)

/-- The affine scheme `X = Spec ℤ`: `O^!`-modules are `ℤ`-modules; the closed subschemes are
`∅` (`false`, complement `X`, restriction the identity) and `X` (`true`, complement `∅`, where
every module vanishes). `O^p`-modules on `X^∧ = X` are `ℤ`-modules acting by `P ⊗_ℤ -`; those on
`∅^∧ = ∅` are modules over the zero ring `O_∅ = ZMod 1`, acting through `i_*` and `⊗_ℤ`; and
`Γ(X, -)` is the underlying abelian group. -/
noncomputable def specIntDatum : LooseDatum.{0} (ModuleCat.{0} ℤ) where
  ClosedSubscheme := Bool
  Compl _ := ModuleCat.{0} ℤ
  restrictCompl b :=
    bif b then (Functor.const (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ PUnit.{1}) else 𝟭 _
  restrictCompl_additive b := by
    cases b
    · exact inferInstanceAs (𝟭 (ModuleCat.{0} ℤ)).Additive
    · exact additive_const_of_isZero (ModuleCat.isZero_of_subsingleton _)
  vanish_mono := fun {b b'} _ hb hF => by
    cases b <;> cases b'
    · exact hF
    · show IsZero (ModuleCat.of ℤ PUnit.{1})
      exact ModuleCat.isZero_of_subsingleton _
    · exact absurd hb (by decide)
    · exact hF
  OP b := match b with
    | false => ModuleCat.{0} (ZMod 1)
    | true => ModuleCat.{0} ℤ
  categoryOP b := match b with
    | false => inferInstanceAs (Category (ModuleCat.{0} (ZMod 1)))
    | true => inferInstanceAs (Category (ModuleCat.{0} ℤ))
  tensor b := match b with
    | false => ModuleCat.restrictScalars (Int.castRingHom (ZMod 1)) ⋙ curriedTensor _
    | true => curriedTensor (ModuleCat.{0} ℤ)
  tensor_additive b P := by
    cases b
    · exact inferInstanceAs (tensorLeft ((ModuleCat.restrictScalars _).obj P)).Additive
    · exact inferInstanceAs (tensorLeft P).Additive
  sections := forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}

/-- On the ordinary scheme `Spec ℤ` every O-module has quasi-compact support, since `X`
is itself a closed subscheme and every module vanishes off it.
Catalogue: rt-def-quasi-compact-support-o-d-complexes. -/
theorem specIntDatum_hasQuasiCompactSupport (M : ModuleCat.{0} ℤ) :
    specIntDatum.HasQuasiCompactSupport M :=
  ⟨true, ModuleCat.isZero_of_subsingleton (ModuleCat.of ℤ PUnit.{1})⟩

/-- The higher right derived functors of a functor that preserves homology (an exact
functor) vanish: `F` carries the quasi-isomorphism `X[0] → I` onto one, so
`R^{n+1}F(X) ≅ H^{n+1}(F(X)[0]) = 0`. -/
theorem isZero_rightDerived_succ_of_preservesHomology {C D : Type*} [Category C] [Abelian C]
    [HasInjectiveResolutions C] [Category D] [Abelian D] (F : C ⥤ D) [F.Additive]
    [F.PreservesHomology] (n : ℕ) (X : C) : IsZero ((F.rightDerived (n + 1)).obj X) := by
  let I := injectiveResolution X
  refine IsZero.of_iso ?_ (I.isoRightDerivedObj F (n + 1))
  refine IsZero.of_iso ?_ (asIso (HomologicalComplex.homologyMap
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map I.ι) (n + 1))).symm
  refine IsZero.of_iso ?_ ((HomologicalComplex.homologyFunctor D _ (n + 1)).mapIso
    ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℕ) 0).app X))
  exact HomologicalComplex.isZero_single_obj_homology _ _ _ _ (by omega)

/-- On the affine scheme `Spec ℤ` every O-module is loose, since `Γ(X, -)` (the
underlying group) is exact, so `R^aΓ = 0` for `a > 0`.
Catalogue: rt-def-loose-o-module-loose-complex. -/
theorem specIntDatum_isLoose (M : ModuleCat.{0} ℤ) : specIntDatum.IsLoose M := by
  refine ⟨specIntDatum_hasQuasiCompactSupport M, fun Y _ P _ a ha => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
  exact isZero_rightDerived_succ_of_preservesHomology
    (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}) n _

/-- Degenerate case: for every datum the zero `O^!`-module is loose (it vanishes off every `Y`,
and `P ⊗ 0 = 0` is injective since the action is additive).
Catalogue: rt-def-loose-o-module-loose-complex. -/
theorem looseDatum_isLoose_of_isZero {C : Type u} [Category.{u} C] [Abelian C]
    [HasInjectiveResolutions C] (L : LooseDatum.{0} C) {F : C} (hF : IsZero F) : L.IsLoose F := by
  refine ⟨hasQuasiCompactSupport_of_isZero _ hF, fun Y _ P _ a ha => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
  have hZ : IsZero (((L.tensor Y).obj P).obj F) := ((L.tensor Y).obj P).map_isZero hF
  have : Injective (((L.tensor Y).obj P).obj F) := Injective.of_iso hZ.isoZero.symm inferInstance
  exact L.sections.isZero_rightDerived_obj_injective_succ n _

/-- Characterisation: a loose `O^!`-module `F` is `Γ`-acyclic, `H^a(X, F) = 0` for `a > 0`, as
soon as some `O^p`-module `P` on a `Y` carrying `F` acts by a functor isomorphic to the identity
(such a `P`, e.g. `O_{Y^∧}` acting on modules supported on `Y^∧`, is flat).
Catalogue: rt-def-loose-o-module-loose-complex. -/
theorem looseDatum_isZero_rightDerived_of_isLoose {C : Type u} [Category.{u} C] [Abelian C]
    [HasInjectiveResolutions C] (L : LooseDatum.{0} C) {F : C} (h : L.IsLoose F)
    {Y : L.ClosedSubscheme} (hY : IsZero ((L.restrictCompl Y).obj F)) (P : L.OP Y)
    (e : (L.tensor Y).obj P ≅ 𝟭 C) (a : ℕ) (ha : 0 < a) :
    IsZero ((L.sections.rightDerived a).obj F) := by
  have hP : L.IsFlat P := (Functor.PreservesMonomorphisms.iso_iff e).mpr inferInstance
  exact (h.2 Y hY P hP a ha).of_iso ((L.sections.rightDerived a).mapIso (e.app F)).symm

/-- The divisible group `ℚ/ℤ`. -/
abbrev RatModInt : Type := ℚ ⧸ (Int.castAddHom ℚ).range

/-- The terms `ℚ, ℚ/ℤ, 0, 0, …` of an injective resolution of `ℤ`. -/
def intResX : ℕ → AddCommGrpCat.{0}
  | 0 => AddCommGrpCat.of ℚ
  | 1 => AddCommGrpCat.of RatModInt
  | _ + 2 => AddCommGrpCat.of PUnit

/-- The differentials `ℚ → ℚ/ℤ → 0 → ⋯` of the resolution. -/
def intResD : ∀ n, intResX n ⟶ intResX (n + 1)
  | 0 => AddCommGrpCat.ofHom (QuotientAddGroup.mk' _)
  | _ + 1 => 0

/-- The cochain complex `ℚ → ℚ/ℤ → 0 → ⋯`. -/
noncomputable def intResComplex : CochainComplex AddCommGrpCat.{0} ℕ :=
  CochainComplex.of intResX intResD (fun _ => comp_zero)

/-- `ℚ/ℤ` is divisible (a quotient of `ℚ`). -/
noncomputable instance ratModInt_divisibleBy : DivisibleBy RatModInt ℤ :=
  (QuotientAddGroup.mk_surjective (s := (Int.castAddHom ℚ).range)).divisibleBy
    (f := QuotientAddGroup.mk' _) fun _ _ => rfl

/-- The trivial group is a zero object. -/
theorem isZero_punit : IsZero (AddCommGrpCat.of PUnit.{1}) :=
  AddCommGrpCat.isZero_of_subsingleton _

/-- `ℚ`, `ℚ/ℤ` and `0` are injective abelian groups. -/
instance intResComplex_injective (n : ℕ) : Injective (intResComplex.X n) :=
  match n with
  | 0 => AddCommGrpCat.injective_of_divisible ℚ
  | 1 => AddCommGrpCat.injective_of_divisible RatModInt
  | _ + 2 => Injective.of_iso isZero_punit.isoZero.symm inferInstance

/-- The first differential is the quotient map `ℚ → ℚ/ℤ`. -/
theorem intResComplex_d_zero :
    intResComplex.d 0 1 = AddCommGrpCat.ofHom (QuotientAddGroup.mk' (Int.castAddHom ℚ).range) :=
  CochainComplex.of_d intResX intResD 0

/-- `ℤ → ℚ → ℚ/ℤ` is zero. -/
theorem intCast_comp_intResComplex_d :
    AddCommGrpCat.ofHom (Int.castAddHom ℚ) ≫ intResComplex.d 0 1 = 0 := by
  rw [intResComplex_d_zero]
  refine AddCommGrpCat.ext fun x => ?_
  exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨x, rfl⟩

/-- The augmentation `ℤ[0] → (ℚ → ℚ/ℤ → 0 → ⋯)`. -/
noncomputable def intResι : (CochainComplex.single₀ AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℤ) ⟶
    intResComplex :=
  (CochainComplex.fromSingle₀Equiv intResComplex _).symm ⟨_, intCast_comp_intResComplex_d⟩

/-- `ℚ → ℚ/ℤ → 0 → ⋯` is exact in positive degrees (`ℚ → ℚ/ℤ` is onto). -/
theorem intResComplex_exactAt_succ (n : ℕ) : intResComplex.ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp),
    ShortComplex.ab_exact_iff]
  intro x _
  cases n with
  | zero =>
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective (s := (Int.castAddHom ℚ).range) x
    exact ⟨y, by simp [intResComplex_d_zero]; rfl⟩
  | succ m =>
    exact ⟨0, Subsingleton.elim (α := PUnit) _ _⟩

/-- The augmentation is a quasi-isomorphism (`0 → ℤ → ℚ → ℚ/ℤ → 0` is exact). -/
instance intResι_quasiIso : QuasiIso intResι := by
  rw [quasiIso_iff]
  intro i
  cases i with
  | zero =>
    rw [quasiIsoAt_iff' _ 0 0 1 CochainComplex.prev_nat_zero (CochainComplex.next ℕ 0),
      ShortComplex.quasiIso_iff_of_zeros _ (by simp; rfl) (by simp; rfl)
        (CochainComplex.of_d_ne intResX intResD (i := 0) (j := 0) (by omega))]
    have hf : intResι.f 0 = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0
        (AddCommGrpCat.of ℤ)).hom ≫ AddCommGrpCat.ofHom (Int.castAddHom ℚ) :=
      HomologicalComplex.mkHomFromSingle_f _ fun k hk => by
        obtain rfl : k = 1 := by simpa using hk.symm
        exact intCast_comp_intResComplex_d
    refine ⟨?_, ?_⟩
    · rw [ShortComplex.ab_exact_iff]
      intro (x : ℚ) hx
      replace hx : QuotientAddGroup.mk' (Int.castAddHom ℚ).range x = 0 := by
        have h := hx
        change intResComplex.d 0 1 x = 0 at h
        rwa [intResComplex_d_zero] at h
      obtain ⟨n, rfl⟩ := (QuotientAddGroup.eq_zero_iff x).mp hx
      refine ⟨(HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0
        (AddCommGrpCat.of ℤ)).inv n, ?_⟩
      change (intResι.f 0) _ = _
      rw [hf]
      simp
      rfl
    · change Mono (intResι.f 0)
      rw [hf]
      have : Mono (AddCommGrpCat.ofHom (Int.castAddHom ℚ)) :=
        (AddCommGrpCat.mono_iff_injective _).mpr Int.cast_injective
      exact @mono_comp _ _ _ _ _ _ inferInstance _ this
  | succ n =>
    rw [quasiIsoAt_iff_exactAt _ _
      (HomologicalComplex.exactAt_single_obj _ _ _ _ (Nat.succ_ne_zero n))]
    exact intResComplex_exactAt_succ n

/-- The injective resolution `ℤ → ℚ → ℚ/ℤ` of `ℤ` in `Ab`. -/
noncomputable def intRes : InjectiveResolution (AddCommGrpCat.of ℤ) where
  cocomplex := intResComplex
  ι := intResι

/-- The non-exact functor `Hom(ℤ/2, -) : Ab ⥤ Ab`. -/
abbrev homZModTwo : AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0} :=
  preadditiveCoyoneda.obj (Opposite.op (AddCommGrpCat.of (ZMod 2)))

/-- `Hom(ℤ/2, ℚ) = 0` (`ℚ` is torsion-free). -/
theorem isZero_homZModTwo_rat : IsZero (homZModTwo.obj (AddCommGrpCat.of ℚ)) := by
  refine @AddCommGrpCat.isZero_of_subsingleton _ ⟨fun g g' => ?_⟩
  have key : ∀ g : AddCommGrpCat.of (ZMod 2) ⟶ AddCommGrpCat.of ℚ, g = 0 := fun g => by
    ext x
    have h2 : (2 : ℤ) • g.hom x = 0 := by
      rw [← map_zsmul, show (2 : ℤ) • x = 0 by fin_cases x <;> decide, map_zero]
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  exact (key g).trans (key g').symm

/-- The map `ℤ/2 → ℚ/ℤ`, `1 ↦ 1/2`. -/
noncomputable def halfHom : AddCommGrpCat.of (ZMod 2) ⟶ AddCommGrpCat.of RatModInt :=
  AddCommGrpCat.ofHom (ZMod.lift 2 ⟨zmultiplesHom RatModInt (QuotientAddGroup.mk (1 / 2 : ℚ)), by
    simp only [zmultiplesHom_apply, Nat.cast_ofNat]
    rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff]
    exact ⟨1, by norm_num⟩⟩)

/-- `1/2 ∉ ℤ`, so `ℤ/2 → ℚ/ℤ`, `1 ↦ 1/2`, is nonzero. -/
theorem halfHom_ne_zero : halfHom ≠ 0 := by
  intro h
  have h1 := congrArg
    (fun g : AddCommGrpCat.of (ZMod 2) ⟶ AddCommGrpCat.of RatModInt => g.hom ((1 : ℤ) : ZMod 2)) h
  simp only [halfHom, AddCommGrpCat.hom_ofHom, AddCommGrpCat.hom_zero, AddMonoidHom.zero_apply,
    ZMod.lift_coe, zmultiplesHom_apply, one_zsmul] at h1
  obtain ⟨n, hn⟩ := (QuotientAddGroup.eq_zero_iff _).mp h1
  have h2 : ((2 * n : ℤ) : ℚ) = 1 := by
    push_cast
    rw [show (n : ℚ) = 1 / 2 from hn]
    norm_num
  norm_cast at h2
  omega

/-- `R^1 Hom(ℤ/2, -)(ℤ) ≅ Hom(ℤ/2, ℚ/ℤ) ≠ 0`, computed on `ℤ → ℚ → ℚ/ℤ`. -/
theorem not_isZero_homZModTwo_rightDerived_one_int :
    ¬ IsZero ((homZModTwo.rightDerived 1).obj (AddCommGrpCat.of ℤ)) := by
  intro h
  let K := (homZModTwo.mapHomologicalComplex (ComplexShape.up ℕ)).obj intResComplex
  have h01 : K.d 0 1 = 0 := (isZero_homZModTwo_rat : IsZero (K.X 0)).eq_of_src _ _
  have h12 : K.d 1 2 = 0 := (homZModTwo.map_isZero isZero_punit : IsZero (K.X 2)).eq_of_tgt _ _
  have hH : IsZero (K.homology 1) := h.of_iso (intRes.isoRightDerivedObj homZModTwo 1).symm
  have hK : IsZero (K.X 1) := hH.of_iso
    ((K.iCyclesIso 1 2 (by simp) h12).symm ≪≫ K.isoHomologyπ 0 1 (by simp) h01)
  exact halfHom_ne_zero (AddCommGrpCat.subsingleton_of_isZero hK |>.elim _ _)

/-- `X` with closed subschemes `∅` (`false`) and `X` (`true`) as in `pointDatum`; `O^p`-modules
act trivially and `Γ(X, -) = Hom(ℤ/2, -)`, which is not exact. -/
noncomputable def homDatum : LooseDatum.{0} AddCommGrpCat.{0} where
  ClosedSubscheme := Bool
  Compl _ := AddCommGrpCat.{0}
  restrictCompl b :=
    bif b then (Functor.const AddCommGrpCat.{0}).obj (AddCommGrpCat.of PUnit.{1}) else 𝟭 _
  restrictCompl_additive b := by
    cases b
    · exact inferInstanceAs (𝟭 AddCommGrpCat.{0}).Additive
    · exact additive_const_of_isZero (AddCommGrpCat.isZero_of_subsingleton _)
  vanish_mono := fun {b b'} _ hb hF => by
    cases b <;> cases b'
    · exact hF
    · show IsZero (AddCommGrpCat.of PUnit.{1})
      exact AddCommGrpCat.isZero_of_subsingleton _
    · exact absurd hb (by decide)
    · exact hF
  OP _ := AddCommGrpCat.{0}
  tensor _ := (Functor.const AddCommGrpCat.{0}).obj (𝟭 AddCommGrpCat.{0})
  tensor_additive _ _ := inferInstanceAs (𝟭 AddCommGrpCat.{0}).Additive
  sections := homZModTwo

/-- Non-instance: for the non-exact `Γ = Hom(ℤ/2, -)`, `ℤ` is not loose, although it has
quasi-compact support: the flat `P` acting by the identity gives `H^1(X, ℤ) = Ext^1(ℤ/2, ℤ) ≠ 0`.
Catalogue: rt-def-loose-o-module-loose-complex. -/
theorem homDatum_not_isLoose_int : ¬ homDatum.IsLoose (AddCommGrpCat.of ℤ) := by
  rintro ⟨-, h⟩
  refine not_isZero_homZModTwo_rightDerived_one_int (h (show homDatum.ClosedSubscheme from true) ?_
    (AddCommGrpCat.of ℤ)
    (inferInstanceAs (𝟭 AddCommGrpCat.{0}).PreservesMonomorphisms) 1 one_pos)
  show IsZero (AddCommGrpCat.of PUnit.{1})
  exact AddCommGrpCat.isZero_of_subsingleton _

end AlgebraicGeometry.LooseSanity

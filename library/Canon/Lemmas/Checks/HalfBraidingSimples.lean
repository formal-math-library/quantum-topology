/-
Half-braidings and their components at the simple objects.
-/
import Canon.Lemmas.Center.Coend
import Canon.TensorCat.DrinfeldCenter

/-!
# Half-braidings over a semisimple monoidal category

In a split semisimple monoidal category a half-braiding of an object `Z` amounts to its components
at the simple objects (Müger, *From subfactors to categories and topology II*, Lemma 3.3).

* `existsUnique_halfBraiding_iff`: isomorphisms `Z ⊗ S i ≅ S i ⊗ Z` at the members of a family of
  simple objects are the components of a half-braiding of `Z`, and then of exactly one, if and only
  if they are compatible with all morphisms `S l ⟶ S i ⊗ S j`.
* `bijective_restrict`: half-braidings of `Z` and compatible families correspond one to one.
* `exists_drinfeldCenter_iff`: the same, read in the Drinfeld centre.
-/

open CategoryTheory CategoryTheory.Semisimple MonoidalCategory TensorCat

universe w v u

namespace Checks.HalfBraidingSimples

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] {I : Type w}
  {S : I → C} {Z : C}

/-- The isomorphisms `e i : Z ⊗ S i ≅ S i ⊗ Z` are compatible with all morphisms from a member of
the family `S` to a tensor product of two members: equation (3.4) of Müger. -/
def IsCompatible (e : ∀ i, Z ⊗ S i ≅ S i ⊗ Z) : Prop :=
  ∀ (i j l : I) (t : S l ⟶ S i ⊗ S j), (e l).hom ≫ t ▷ Z =
    Z ◁ t ≫ (α_ Z (S i) (S j)).inv ≫ (e i).hom ▷ S j ≫ (α_ (S i) Z (S j)).hom ≫
      S i ◁ (e j).hom ≫ (α_ (S i) (S j) Z).inv

omit [Preadditive C] in
/-- The components of a half-braiding are compatible. -/
theorem isCompatible_of_halfBraiding (b : HalfBraiding Z) :
    IsCompatible fun i => b.β (S i) := fun i j l t => by
  rw [← b.monoidal, b.naturality]

/-- The morphism `Z ⊗ U ⟶ U ⊗ Z` that is `e i` on each summand `S i` of `U`. -/
def extend (e : ∀ i, Z ⊗ S i ≅ S i ⊗ Z) {U : C} (D : Decomposition S U) : Z ⊗ U ⟶ U ⊗ Z :=
  ∑ j, Z ◁ D.π j ≫ (e (D.idx j)).hom ≫ D.ι j ▷ Z

/-- The morphism `U ⊗ Z ⟶ Z ⊗ U` that is the inverse of `e i` on each summand `S i` of `U`. -/
def extendInv (e : ∀ i, Z ⊗ S i ≅ S i ⊗ Z) {U : C} (D : Decomposition S U) : U ⊗ Z ⟶ Z ⊗ U :=
  ∑ j, D.π j ▷ Z ≫ (e (D.idx j)).inv ≫ Z ◁ D.ι j

variable [MonoidalPreadditive C] {k : Type*} [Semiring k] [Linear k C] [MonoidalLinear k C]

/-- Two morphisms out of `Z ⊗ U` agree if they agree on the summands of `U`. -/
theorem whiskerLeft_ext {U W : C} (D : Decomposition S U) {f g : Z ⊗ U ⟶ W}
    (h : ∀ j, Z ◁ D.ι j ≫ f = Z ◁ D.ι j ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← MonoidalCategory.whiskerLeft_id, ← D.total,
    whiskerLeft_sum, Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc, h]

/-- Morphisms between members of the family commute with the isomorphisms `e i`, since they are
scalars. -/
theorem naturality_member (hS : CenterInduction.IsSplitSemisimple k S)
    (e : ∀ i, Z ⊗ S i ≅ S i ⊗ Z) {i j : I} (g : S i ⟶ S j) :
    Z ◁ g ≫ (e j).hom = (e i).hom ≫ g ▷ Z := by
  by_cases h : i = j
  · subst h
    obtain ⟨c, rfl⟩ := hS.scalar i g
    simp
  · simp [hS.orth.eq_zero h g]

/-- On the summands of `U`, and on every morphism from a member of the family, the extension is
given by the isomorphisms `e i`. -/
theorem whiskerLeft_extend (hS : CenterInduction.IsSplitSemisimple k S)
    (e : ∀ i, Z ⊗ S i ≅ S i ⊗ Z) {U : C} (D : Decomposition S U) {i : I} (s : S i ⟶ U) :
    Z ◁ s ≫ extend e D = (e i).hom ≫ s ▷ Z := by
  conv_rhs => rw [← D.comp_total s, sum_whiskerRight, Preadditive.comp_sum]
  rw [extend, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← Category.assoc,
    naturality_member hS e (s ≫ D.π j), Category.assoc, ← comp_whiskerRight]

/-- The extension is natural. -/
theorem extend_naturality (hS : CenterInduction.IsSplitSemisimple k S)
    (e : ∀ i, Z ⊗ S i ≅ S i ⊗ Z) {U V : C} (D : Decomposition S U) (E : Decomposition S V)
    (f : U ⟶ V) : Z ◁ f ≫ extend e E = extend e D ≫ f ▷ Z := by
  refine whiskerLeft_ext D fun j => ?_
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_extend hS, ← Category.assoc,
    whiskerLeft_extend hS, Category.assoc, ← comp_whiskerRight]

/-- The extension is an isomorphism. -/
theorem extend_extendInv (hS : CenterInduction.IsSplitSemisimple k S)
    (e : ∀ i, Z ⊗ S i ≅ S i ⊗ Z) {U : C} (D : Decomposition S U) :
    extend e D ≫ extendInv e D = 𝟙 (Z ⊗ U) ∧ extendInv e D ≫ extend e D = 𝟙 (U ⊗ Z) := by
  constructor
  · refine whiskerLeft_ext D fun j => ?_
    rw [← Category.assoc, whiskerLeft_extend hS, extendInv, Preadditive.comp_sum, Category.comp_id]
    have h : ∀ l, ((e (D.idx j)).hom ≫ D.ι j ▷ Z) ≫ D.π l ▷ Z ≫ (e (D.idx l)).inv ≫ Z ◁ D.ι l =
        Z ◁ ((D.ι j ≫ D.π l) ≫ D.ι l) := fun l => by
      rw [Category.assoc, ← comp_whiskerRight_assoc, ← Category.assoc (e (D.idx j)).hom,
        ← naturality_member hS e (D.ι j ≫ D.π l)]
      simp
    rw [Finset.sum_congr rfl fun l _ => h l, ← whiskerLeft_sum, D.comp_total]
  · rw [extendInv, Preadditive.sum_comp]
    have h : ∀ l, (D.π l ▷ Z ≫ (e (D.idx l)).inv ≫ Z ◁ D.ι l) ≫ extend e D =
        (D.π l ≫ D.ι l) ▷ Z := fun l => by
      rw [Category.assoc, Category.assoc, whiskerLeft_extend hS]
      simp
    rw [Finset.sum_congr rfl fun l _ => h l, ← sum_whiskerRight, D.total, id_whiskerRight]

/-- Through a tensor product of two members of the family, the composite of the extensions to the
factors of `U ⊗ V` is the composite of two of the isomorphisms `e i`. -/
theorem whiskerLeft_extend_extend (hS : CenterInduction.IsSplitSemisimple k S)
    (e : ∀ i, Z ⊗ S i ≅ S i ⊗ Z) {U V : C} (D : Decomposition S U) (E : Decomposition S V)
    {i j : I} (s : S i ⟶ U) (t : S j ⟶ V) :
    Z ◁ (s ⊗ₘ t) ≫ (α_ Z U V).inv ≫ extend e D ▷ V ≫ (α_ U Z V).hom ≫ U ◁ extend e E ≫
        (α_ U V Z).inv =
      (α_ Z (S i) (S j)).inv ≫ (e i).hom ▷ S j ≫ (α_ (S i) Z (S j)).hom ≫ S i ◁ (e j).hom ≫
        (α_ (S i) (S j) Z).inv ≫ (s ⊗ₘ t) ▷ Z := by
  have h₁ : Z ◁ (s ⊗ₘ t) ≫ (α_ Z U V).inv =
      (α_ Z (S i) (S j)).inv ≫ (Z ◁ s) ▷ S j ≫ (Z ⊗ U) ◁ t := by
    simp [tensorHom_def]
  have h₂ : (Z ◁ s) ▷ S j ≫ extend e D ▷ S j = (e i).hom ▷ S j ≫ (s ▷ Z) ▷ S j := by
    rw [← comp_whiskerRight, whiskerLeft_extend hS, comp_whiskerRight]
  have h₃ : U ◁ Z ◁ t ≫ U ◁ extend e E = U ◁ (e j).hom ≫ U ◁ t ▷ Z := by
    rw [← MonoidalCategory.whiskerLeft_comp, whiskerLeft_extend hS,
      MonoidalCategory.whiskerLeft_comp]
  have h₄ : (s ⊗ₘ t) ▷ Z = (s ▷ S j) ▷ Z ≫ (U ◁ t) ▷ Z := by
    rw [tensorHom_def, comp_whiskerRight]
  rw [reassoc_of% h₁, whisker_exchange_assoc, reassoc_of% h₂,
    associator_naturality_right_assoc, reassoc_of% h₃, h₄, associator_naturality_left_assoc,
    ← whisker_exchange_assoc]
  simp

/-- The extension of compatible isomorphisms to a tensor product is the composite of the
extensions to the factors. -/
theorem extend_tensor (hS : CenterInduction.IsSplitSemisimple k S)
    {e : ∀ i, Z ⊗ S i ≅ S i ⊗ Z} (he : IsCompatible e) {U V : C} (D : Decomposition S U)
    (E : Decomposition S V) (F : Decomposition S (U ⊗ V)) :
    extend e F = (α_ Z U V).inv ≫ extend e D ▷ V ≫ (α_ U Z V).hom ≫ U ◁ extend e E ≫
      (α_ U V Z).inv := by
  refine whiskerLeft_ext F fun l => ?_
  have h : F.ι l = ∑ a, ∑ b, (F.ι l ≫ (D.π a ⊗ₘ E.π b)) ≫ (D.ι a ⊗ₘ E.ι b) := by
    simp only [Category.assoc, tensorHom_comp_tensorHom]
    simp only [← Preadditive.comp_sum, ← tensor_sum, ← sum_tensor, D.total, E.total]
    simp
  rw [h]
  simp only [whiskerLeft_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [whiskerLeft_extend hS, comp_whiskerRight, ← Category.assoc, he]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [whiskerLeft_extend_extend hS]

/-- **Müger's Lemma 3.3.** In a split semisimple category, isomorphisms `Z ⊗ S i ≅ S i ⊗ Z` at the
simple objects are the components of exactly one half-braiding of `Z` if they are compatible, and of
none otherwise. -/
theorem existsUnique_halfBraiding_iff (hS : CenterInduction.IsSplitSemisimple k S)
    (e : ∀ i, Z ⊗ S i ≅ S i ⊗ Z) :
    (∃! b : HalfBraiding Z, ∀ i, b.β (S i) = e i) ↔ IsCompatible e := by
  constructor
  · rintro ⟨b, hb, -⟩
    obtain rfl : (fun i => b.β (S i)) = e := funext hb
    exact isCompatible_of_halfBraiding b
  · intro he
    let D : ∀ U, Decomposition S U := fun U => (hS.decomp U).some
    let b : HalfBraiding Z :=
      { β U := ⟨extend e (D U), extendInv e (D U), (extend_extendInv hS e _).1,
          (extend_extendInv hS e _).2⟩
        monoidal U V := extend_tensor hS he _ _ _
        naturality f := extend_naturality hS e _ _ f }
    have hb : ∀ i, b.β (S i) = e i := fun i => Iso.ext <| by
      simpa using whiskerLeft_extend hS e (D (S i)) (𝟙 (S i))
    refine ⟨b, hb, fun b' hb' => ?_⟩
    have h : b'.β = b.β := funext fun U => Iso.ext <| whiskerLeft_ext (D U) fun j => by
      rw [b'.naturality, b.naturality, hb, hb']
    cases b'
    cases h
    rfl

variable (S Z) in
/-- The half-braidings of `Z` correspond to the compatible families of isomorphisms
`Z ⊗ S i ≅ S i ⊗ Z` at the simple objects. -/
theorem bijective_restrict (hS : CenterInduction.IsSplitSemisimple k S) :
    Function.Bijective fun b : HalfBraiding Z =>
      (⟨fun i => b.β (S i), isCompatible_of_halfBraiding b⟩ :
        {e : ∀ i, Z ⊗ S i ≅ S i ⊗ Z // IsCompatible e}) := by
  refine ⟨fun b b' h => ?_, fun e => ?_⟩
  · have h := congrFun (congrArg Subtype.val h)
    exact ((existsUnique_halfBraiding_iff hS _).2 (isCompatible_of_halfBraiding b')).unique h
      fun _ => rfl
  · obtain ⟨b, hb, -⟩ := (existsUnique_halfBraiding_iff hS e.1).2 e.2
    exact ⟨b, Subtype.ext (funext hb)⟩

/-- Over a split semisimple category, isomorphisms `Z ⊗ S i ≅ S i ⊗ Z` at the simple objects come
from an object of the Drinfeld centre over `Z` if and only if they are compatible. -/
theorem exists_drinfeldCenter_iff (hS : CenterInduction.IsSplitSemisimple k S)
    (e : ∀ i, Z ⊗ S i ≅ S i ⊗ Z) :
    (∃ b : HalfBraiding Z, ∀ i, DrinfeldCenter.halfBraiding (DrinfeldCenter.mk Z b) (S i) = e i) ↔
      IsCompatible e :=
  ⟨fun ⟨b, hb⟩ => by
    obtain rfl : (fun i => b.β (S i)) = e := funext hb
    exact isCompatible_of_halfBraiding b,
    fun he => ((existsUnique_halfBraiding_iff hS e).2 he).exists⟩

end Checks.HalfBraidingSimples

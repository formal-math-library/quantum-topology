import Canon.CategoryTheory.Preadditive.Graded
import Canon.Lemmas.GradedCategory.TwoColour
import Mathlib.Algebra.Category.Grp.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.CategoryTheory.Monoidal.Ring

namespace CategoryTheory.PreadditiveGradedSanity

universe u v

open CategoryTheory Limits GradedPreadditive

/-- Test (preadditive category): abelian groups form a preadditive category, homomorphisms
being added pointwise. -/
theorem addCommGrp_preadditive {P Q : AddCommGrpCat.{u}} (f g : P ⟶ Q) (x : P) :
    Nonempty (Preadditive AddCommGrpCat.{u}) ∧ (f + g) x = f x + g x :=
  ⟨⟨inferInstance⟩, AddCommGrpCat.hom_add_apply f g x⟩

/-- Test (preadditive category), second clause: the category of sets, with no group structure
on its hom sets, is not preadditive (a preadditive category has a zero map `PUnit ⟶ PEmpty`). -/
theorem type_not_preadditive : ¬ Nonempty (Preadditive (Type u)) := by
  rintro ⟨P⟩
  exact ((0 : (PUnit.{u + 1} : Type u) ⟶ PEmpty.{u + 1}) PUnit.unit).elim

/-- Test (formal `ℤ`-linear combinations): in `Free ℤ C` composition of generators is the
composition of `C`, and a generator `f` has infinite order (the homs are free abelian groups). -/
theorem free_int {C : Type u} [Category.{v} C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (Finsupp.single f (1 : ℤ) ≫ Finsupp.single g 1 : Free.of ℤ X ⟶ Free.of ℤ Z) =
      Finsupp.single (f ≫ g) 1 ∧
    ∀ n : ℤ, n ≠ 0 → (n • Finsupp.single f (1 : ℤ) : (X ⟶ Y) →₀ ℤ) ≠ 0 := by
  refine ⟨by simpa using Free.single_comp_single (R := ℤ) (C := C) f g (1 : ℤ) 1,
    fun n hn h => hn ?_⟩
  simpa using congrArg (fun p : (X ⟶ Y) →₀ ℤ => p f) h

/-- Degenerate (formal `ℤ`-linear combinations): with no morphism `X ⟶ Y` in `C`, the hom group
`Free.of ℤ X ⟶ Free.of ℤ Y` is trivial (the only formal combination is the empty one). -/
theorem free_subsingleton_of_isEmpty {C : Type u} [Category.{v} C] {X Y : C}
    [IsEmpty (X ⟶ Y)] : Subsingleton (Free.of ℤ X ⟶ Free.of ℤ Y) :=
  ⟨fun (_ _ : (X ⟶ Y) →₀ ℤ) => Finsupp.ext fun (x : X ⟶ Y) => isEmptyElim x⟩

/-- Test (enriched category): a category enriched over `Set` is exactly an ordinary category. -/
theorem enriched_type (C : Type u) : Nonempty (EnrichedCategory (Type v) C ≃ Category.{v} C) :=
  ⟨enrichedCategoryTypeEquivCategory C⟩

/-- Agreement (enriched category): in the `Type`-enrichment of an ordinary category, the hom object
`X ⟶[Type v] Y` is the hom type `X ⟶ Y` and enriched composition is `≫`. -/
theorem enriched_type_hom_comp (C : Type u) [Category.{v} C] (X Y Z : C) (f : X ⟶ Y)
    (g : Y ⟶ Z) :
    letI := enrichedCategoryTypeOfCategory C
    (X ⟶[Type v] Y) = (X ⟶ Y) ∧ eComp (Type v) X Y Z ⟨f, g⟩ = f ≫ g :=
  ⟨rfl, rfl⟩

/-- The additive envelope: `Mat_ C` has finite biproducts, and `C` sits in it as a full
subcategory via `Mat_.embedding C`. `Mat_ C` is the library's model of Rouquier's additive
closure of `C` (p. 6), whose objects are formal finite direct sums of objects of `C`; the
restriction equivalence stated on p. 6 is
`CategoryTheory.PreadditiveGradedWidening.mat_restriction_isEquivalence`. -/
theorem mat_hasFiniteBiproducts_embedding (C : Type u) [Category.{v} C] [Preadditive C] :
    HasFiniteBiproducts (Mat_ C) ∧ (Mat_.embedding C).Full ∧ (Mat_.embedding C).Faithful :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- Degenerate (additive envelope): the empty family is a zero object of `Mat_ C`. -/
theorem mat_isZero_empty (C : Type u) [Category.{v} C] [Preadditive C] :
    IsZero ({ ι := PEmpty, X := PEmpty.elim } : Mat_ C) :=
  ⟨fun _ => ⟨⟨⟨fun i => PEmpty.elim i⟩, fun _ => Mat_.hom_ext _ _ fun i => PEmpty.elim i⟩⟩,
    fun _ => ⟨⟨⟨fun _ j => PEmpty.elim j⟩, fun _ => Mat_.hom_ext _ _ fun _ j => PEmpty.elim j⟩⟩⟩

open scoped CategoryTheory.CommRingObj in
/-- For a commutative ring object `Z`, each `Hom(X, Z)` is a commutative ring under the
operations of `Z`. In particular multiplication distributes over addition and is commutative. -/
theorem commRingObj_hom {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [BraidedCategory C] (Z X : C) [CommRingObj Z] (a b c : X ⟶ Z) :
    a * (b + c) = a * b + a * c ∧ a * b = b * a :=
  ⟨mul_add a b c, mul_comm a b⟩

open scoped CategoryTheory.CommRingObj MonoidalCategory in
/-- Degenerate (ring object): the terminal object `𝟙_ C` carries a commutative ring object
structure, and under any such structure `0 = 1` in every `Hom(X, 𝟙_ C)` (the zero ring). -/
theorem commRingObj_tensorUnit {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [BraidedCategory C] :
    Nonempty (CommRingObj (𝟙_ C)) ∧
      ∀ (_ : CommRingObj (𝟙_ C)) (X : C), (0 : X ⟶ 𝟙_ C) = 1 :=
  ⟨⟨{ mul_add := CartesianMonoidalCategory.toUnit_unique _ _
      add_mul := CartesianMonoidalCategory.toUnit_unique _ _ }⟩,
    fun _ _ => CartesianMonoidalCategory.toUnit_unique _ _⟩

/-- The family `⊤` in degree `i₀`, `⊥` elsewhere, is an internal direct sum. -/
theorem isInternal_single (M : Type u) [AddCommGroup M] (i₀ : ℤ) :
    DirectSum.IsInternal (fun i : ℤ => if i = i₀ then (⊤ : AddSubgroup M) else ⊥) := by
  set A := fun i : ℤ => if i = i₀ then (⊤ : AddSubgroup M) else ⊥
  have key : ∀ x : DirectSum ℤ (fun i => A i), x = DirectSum.of (fun i => A i) i₀ (x i₀) := by
    intro x
    refine DFinsupp.ext fun i => ?_
    by_cases h : i = i₀
    · subst h; rw [DirectSum.of_eq_same]
    · have hx : ((x i : A i) : M) ∈ A i := (x i).2
      simp only [A, h, if_false, AddSubgroup.mem_bot] at hx
      rw [DirectSum.of_eq_of_ne i₀ i _ h]
      exact Subtype.ext hx
  refine ⟨fun x y hxy => ?_, fun m => ⟨DirectSum.of (fun i => A i) i₀ ⟨m, by simp [A]⟩, ?_⟩⟩
  · rw [key x, key y] at hxy ⊢
    simp only [DirectSum.coeAddMonoidHom_of] at hxy
    rw [Subtype.ext hxy]
  · rw [DirectSum.coeAddMonoidHom_of]

/-- Composition respects the concentrated gradings. -/
theorem comp_mem_ite {C : Type u} [Category.{v} C] [Preadditive C] {X Y Z : C} {s t i j l : ℤ}
    (hl : i + j = l) {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : f ∈ (if s = i then ⊤ else ⊥ : AddSubgroup (X ⟶ Y)))
    (hg : g ∈ (if t = j then ⊤ else ⊥ : AddSubgroup (Y ⟶ Z))) :
    f ≫ g ∈ (if s + t = l then ⊤ else ⊥ : AddSubgroup (X ⟶ Z)) := by
  by_cases hs : s = i
  · by_cases ht : t = j
    · rw [if_pos (by rw [hs, ht, hl])]; exact AddSubgroup.mem_top _
    · rw [if_neg ht, AddSubgroup.mem_bot] at hg; rw [hg, Limits.comp_zero]; exact zero_mem _
  · rw [if_neg hs, AddSubgroup.mem_bot] at hf; rw [hf, Limits.zero_comp]; exact zero_mem _

/-- The objects `⟨n⟩`, `n : ℤ`, of the example `ShiftZ k`. -/
structure ShiftZ (k : ℤ) where
  /-- The index. -/
  n : ℤ

/-- Every hom group of `ShiftZ k` is `ℤ`, composition is multiplication. -/
instance (k : ℤ) : Category.{0} (ShiftZ k) where
  Hom _ _ := ℤ
  id _ := (1 : ℤ)
  comp f g := Int.mul f g
  id_comp f := Int.one_mul f
  comp_id f := Int.mul_one f
  assoc f g h := Int.mul_assoc f g h

/-- `ShiftZ k` is preadditive. -/
instance (k : ℤ) : Preadditive (ShiftZ k) where
  homGroup _ _ := inferInstanceAs (AddCommGroup ℤ)
  add_comp _ _ _ f f' g := Int.add_mul f f' g
  comp_add _ _ _ f g g' := Int.mul_add f g g'

/-- `Hom(⟨a⟩, ⟨b⟩)` in `ShiftZ k` is concentrated in degree `k (b - a)`. -/
instance (k : ℤ) : GradedPreadditive (ShiftZ k) where
  homDeg a b s := if s = k * (b.n - a.n) then ⊤ else ⊥
  isInternal a b := isInternal_single _ _
  id_mem a := by simp
  comp_mem hf hg := comp_mem_ite (by ring) hf hg

/-- The generator `1 : ⟨a⟩ ⟶ ⟨b⟩` of a hom group of `ShiftZ k`. -/
def gen {k : ℤ} (a b : ShiftZ k) : a ⟶ b := (1 : ℤ)

/-- `f ∈ Hom^s(⟨a⟩, ⟨b⟩)` in `ShiftZ k` iff `s = k (b - a)` or `f = 0`. -/
theorem mem_homDeg_shiftZ {k : ℤ} {a b : ShiftZ k} (f : a ⟶ b) (s : ℤ) :
    f ∈ homDeg a b s ↔ (s = k * (b.n - a.n) ∨ f = 0) := by
  change f ∈ (if s = k * (b.n - a.n) then ⊤ else ⊥ : AddSubgroup (a ⟶ b)) ↔ _
  split_ifs with h <;> simp [h]

/-- Abelian groups with every homomorphism in degree `0`. -/
instance : GradedPreadditive AddCommGrpCat.{u} where
  homDeg _ _ s := if s = 0 then ⊤ else ⊥
  isInternal _ _ := isInternal_single _ _
  id_mem _ := by simp
  comp_mem hf hg := comp_mem_ite (add_zero 0) hf hg

/-- Characterisation: a morphism homogeneous of two different degrees is zero (the grading is a
direct sum, not a filtration or a cover). -/
theorem eq_zero_of_mem_of_mem {C : Type u} [Category.{v} C] [Preadditive C] [GradedPreadditive C]
    {X Y : C} {s t : ℤ} (hst : s ≠ t) {f : X ⟶ Y} (hs : f ∈ homDeg X Y s)
    (ht : f ∈ homDeg X Y t) : f = 0 :=
  AddSubgroup.disjoint_def.mp ((isInternal X Y).addSubgroup_iSupIndep.pairwiseDisjoint hst) hs ht

/-- Example: in `ShiftZ 1` the generator `1 : ⟨0⟩ ⟶ ⟨2⟩` has degree `2` and only
degree `2`. -/
theorem shiftZ_degree :
    gen (⟨0⟩ : ShiftZ 1) ⟨2⟩ ∈ homDeg _ _ 2 ∧
      ∀ s : ℤ, s ≠ 2 → gen (⟨0⟩ : ShiftZ 1) ⟨2⟩ ∉ homDeg _ _ s := by
  have h2 : gen (⟨0⟩ : ShiftZ 1) ⟨2⟩ ∈ homDeg _ _ 2 := by
    rw [mem_homDeg_shiftZ]; left; norm_num
  exact ⟨h2, fun s hs h => one_ne_zero (α := ℤ) (eq_zero_of_mem_of_mem hs h h2)⟩

/-- Example: `ShiftZ 1` admits translation, `⟨a⟩{m} = ⟨a + m⟩`. -/
theorem hasTranslation_shiftZ_one : HasTranslation (ShiftZ 1) := by
  intro X m
  refine ⟨⟨X.n + m⟩, ⟨gen _ _, gen _ _, Int.mul_one 1, Int.mul_one 1⟩, ?_⟩
  rw [mem_homDeg_shiftZ]; left; ring

/-- Non-instance: with every morphism in degree `0` (`ShiftZ 0`) there is no isomorphism of
degree `1`, so no translation. -/
theorem not_hasTranslation_shiftZ_zero : ¬ HasTranslation (ShiftZ 0) := by
  intro h
  obtain ⟨Y, e, he⟩ := h ⟨0⟩ 1
  rw [mem_homDeg_shiftZ] at he
  rcases he with he | he
  · simp at he
  have := e.hom_inv_id
  rw [he, Limits.zero_comp] at this
  exact (zero_ne_one : (0 : ℤ) ≠ 1) this

/-- Every morphism is a sum of homogeneous morphisms: the homogeneous pieces span the group of
morphisms. -/
theorem mem_iSup_homDeg {C : Type u} [Category.{v} C] [Preadditive C] [GradedPreadditive C]
    {X Y : C} (f : X ⟶ Y) : f ∈ ⨆ s, homDeg X Y s := by
  obtain ⟨x, rfl⟩ := (isInternal X Y).2 f
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | of i a => rw [DirectSum.coeAddMonoidHom_of]; exact AddSubgroup.mem_iSup_of_mem i a.2
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

/-- Some graded preadditive category has a nonzero morphism of degree `1`: a grading need not
be concentrated in degree `0`. Here it is the generator `⟨0⟩ ⟶ ⟨1⟩` of `ShiftZ 1`. -/
theorem exists_mem_homDeg_one_ne_zero :
    ∃ (C : Type) (_ : Category.{0} C) (_ : Preadditive C) (_ : GradedPreadditive C) (X Y : C)
      (f : X ⟶ Y), f ∈ homDeg X Y 1 ∧ f ≠ 0 :=
  ⟨ShiftZ 1, inferInstance, inferInstance, inferInstance, ⟨0⟩, ⟨1⟩, gen _ _,
    (mem_homDeg_shiftZ _ _).2 (Or.inl (by norm_num)), one_ne_zero (α := ℤ)⟩

/-- Admitting translation is a condition: some graded preadditive category, here `ShiftZ 0`,
does not admit it. -/
theorem exists_not_hasTranslation :
    ∃ (C : Type) (_ : Category.{0} C) (_ : Preadditive C) (_ : GradedPreadditive C),
      ¬ HasTranslation C :=
  ⟨ShiftZ 0, inferInstance, inferInstance, inferInstance, not_hasTranslation_shiftZ_zero⟩

/-- Example: abelian groups, every homomorphism in degree `0`, form a graded additive category. -/
theorem addCommGrp_gradedAdditive : Nonempty (GradedAdditive AddCommGrpCat.{u}) := by
  have h0 : ∀ {X Y : AddCommGrpCat.{u}} (f : X ⟶ Y), f ∈ homDeg X Y 0 := fun {X Y} f => by
    change f ∈ (if (0 : ℤ) = 0 then ⊤ else ⊥ : AddSubgroup (X ⟶ Y)); simp
  exact ⟨{ toGradedPreadditive := inferInstance
           hasZeroObject := inferInstance
           exists_bicone := fun X Y => ⟨BinaryBiproduct.bicone X Y,
             ⟨BinaryBiproduct.isBilimit X Y⟩, ⟨0, h0 _⟩, ⟨0, h0 _⟩, ⟨0, h0 _⟩, ⟨0, h0 _⟩⟩ }⟩

/-- If a homogeneous `i : X ⟶ Z` has a homogeneous left inverse `p : Z ⟶ X`, the degree
of `p` may be taken to be minus that of `i`: the two degrees cancel, unless `X` is zero, in which
case `p` is zero and has every degree. -/
theorem exists_mem_neg_of_comp_eq_id {C : Type u} [Category.{v} C] [Preadditive C]
    [GradedPreadditive C] {X Z : C} {i : X ⟶ Z} {p : Z ⟶ X} (h : i ≫ p = 𝟙 X)
    (hi : ∃ s, i ∈ homDeg X Z s) (hp : ∃ s, p ∈ homDeg Z X s) :
    ∃ c, i ∈ homDeg X Z c ∧ p ∈ homDeg Z X (-c) := by
  obtain ⟨c, hc⟩ := hi
  obtain ⟨d, hd⟩ := hp
  refine ⟨c, hc, ?_⟩
  by_cases hcd : c + d = 0
  · rwa [show -c = d by omega]
  · have h1 := comp_mem hc hd
    rw [h] at h1
    have h0 : 𝟙 X = 0 := eq_zero_of_mem_of_mem hcd h1 (id_mem X)
    rw [show p = 0 by rw [← Category.comp_id p, h0, comp_zero]]
    exact zero_mem _

/-- Characterisation: a direct sum of a graded additive category shifts degrees by the degrees
`c`, `d` of its injections: a morphism out of it has degree `s` iff its restrictions along the
injections have degrees `c + s` and `d + s`. -/
theorem exists_bicone_mem_iff {C : Type u} [Category.{v} C] [Preadditive C] [GradedAdditive C]
    (X Y Z : C) (s : ℤ) : ∃ (b : BinaryBicone X Y) (c d : ℤ), Nonempty b.IsBilimit ∧
      ∀ f : b.pt ⟶ Z, f ∈ homDeg b.pt Z s ↔
        (b.inl ≫ f ∈ homDeg X Z (c + s) ∧ b.inr ≫ f ∈ homDeg Y Z (d + s)) := by
  obtain ⟨b, ⟨hb⟩, h1, h2, h3, h4⟩ := GradedAdditive.exists_bicone X Y
  obtain ⟨c, h3, h1⟩ := exists_mem_neg_of_comp_eq_id b.inl_fst h3 h1
  obtain ⟨d, h4, h2⟩ := exists_mem_neg_of_comp_eq_id b.inr_snd h4 h2
  refine ⟨b, c, d, ⟨hb⟩, fun f => ⟨fun hf => ⟨comp_mem h3 hf, comp_mem h4 hf⟩,
    fun ⟨hl, hr⟩ => ?_⟩⟩
  have e : f = b.fst ≫ (b.inl ≫ f) + b.snd ≫ (b.inr ≫ f) := by
    rw [← Category.assoc, ← Category.assoc, ← Preadditive.add_comp, IsBilimit.binary_total hb,
      Category.id_comp]
  rw [e]
  exact add_mem (by simpa using comp_mem h1 hl) (by simpa using comp_mem h2 hr)

/-- Non-instance: `ShiftZ 1` is not graded additive, having no zero object (`End ⟨n⟩ = ℤ`). -/
theorem shiftZ_not_gradedAdditive : GradedAdditive (ShiftZ 1) → False := fun h => by
  obtain ⟨Z, hZ⟩ := h.hasZeroObject.zero
  exact (zero_ne_one : (0 : ℤ) ≠ 1) (hZ.eq_of_src 0 (𝟙 Z))

/-- Link: a grading underlies a graded additive structure exactly when it has homogeneous
biproducts, so `GradedAdditive` and `HasHomogeneousBiproducts` are one notion. -/
theorem gradedAdditive_iff_hasHomogeneousBiproducts {C : Type u} [Category.{v} C] [Preadditive C]
    [G : GradedPreadditive C] :
    (∃ A : GradedAdditive C, A.toGradedPreadditive = G) ↔ HasHomogeneousBiproducts C := by
  constructor
  · rintro ⟨A, rfl⟩
    exact ⟨A.hasZeroObject, A.exists_bicone⟩
  · rintro ⟨h0, hb⟩
    exact ⟨{ toGradedPreadditive := G, hasZeroObject := h0, exists_bicone := hb }, rfl⟩

/-- Non-instance: `ShiftZ 1` is not graded additive as printed, having no zero object
(`End ⟨n⟩ = ℤ`). -/
theorem shiftZ_not_hasHomogeneousBiproducts : ¬ HasHomogeneousBiproducts (ShiftZ 1) := fun h => by
  obtain ⟨Z, hZ⟩ := h.1.zero
  exact (zero_ne_one : (0 : ℤ) ≠ 1) (hZ.eq_of_src 0 (𝟙 Z))

/-- An abelian group placed in the single degree `n`. -/
structure DegAb where
  /-- The group. -/
  G : AddCommGrpCat.{0}
  /-- Its degree. -/
  n : ℤ

/-- All group homomorphisms. -/
instance : Category.{0} DegAb where
  Hom X Y := X.G ⟶ Y.G
  id X := 𝟙 X.G
  comp f g := f ≫ g
  id_comp {X Y} f := @Category.id_comp AddCommGrpCat _ X.G Y.G f
  comp_id {X Y} f := @Category.comp_id AddCommGrpCat _ X.G Y.G f
  assoc {W X Y Z} f g h := @Category.assoc AddCommGrpCat _ W.G X.G Y.G Z.G f g h

/-- `DegAb` is preadditive, as `AddCommGrpCat` is. -/
instance : Preadditive DegAb where
  homGroup X Y := inferInstanceAs (AddCommGroup (X.G ⟶ Y.G))
  add_comp _ _ _ f f' g := Preadditive.add_comp (C := AddCommGrpCat) _ _ _ f f' g
  comp_add _ _ _ f g g' := Preadditive.comp_add (C := AddCommGrpCat) _ _ _ f g g'

/-- `Hom(X, Y)` in `DegAb` is concentrated in degree `Y.n - X.n`. -/
instance : GradedPreadditive DegAb where
  homDeg X Y s := if s = Y.n - X.n then ⊤ else ⊥
  isInternal _ _ := isInternal_single _ _
  id_mem _ := by simp only [sub_self, ↓reduceIte, AddSubgroup.mem_top]
  comp_mem hf hg := comp_mem_ite (by ring) hf hg

/-- `f ∈ Hom^s(X, Y)` in `DegAb` iff `s = Y.n - X.n` or `f = 0`. -/
theorem mem_homDeg_degAb {X Y : DegAb} (f : X ⟶ Y) (s : ℤ) :
    f ∈ homDeg X Y s ↔ (s = Y.n - X.n ∨ f = 0) := by
  change f ∈ (if s = Y.n - X.n then ⊤ else ⊥ : AddSubgroup (X ⟶ Y)) ↔ _
  split_ifs with h <;> simp only [h, AddSubgroup.mem_top, AddSubgroup.mem_bot, true_or, false_or]

/-- The identity of `ℤ` placed in any degree is not zero. -/
theorem degAb_id_ne_zero (n : ℤ) : 𝟙 (⟨AddCommGrpCat.of ℤ, n⟩ : DegAb) ≠ 0 := by
  intro h
  have h1 := congrArg
    (fun f : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ => AddCommGrpCat.Hom.hom f (1 : ℤ)) h
  change AddCommGrpCat.Hom.hom (𝟙 (AddCommGrpCat.of ℤ)) (1 : ℤ) =
    AddCommGrpCat.Hom.hom (0 : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ) 1 at h1
  simp only [AddCommGrpCat.hom_id, AddMonoidHom.id_apply, AddCommGrpCat.hom_zero,
    AddMonoidHom.zero_apply, one_ne_zero] at h1

/-- Every morphism `X ⟶ Y` of `DegAb` is homogeneous of degree `Y.n - X.n`. -/
theorem degAb_mem {X Y : DegAb} (f : X ⟶ Y) : f ∈ homDeg X Y (Y.n - X.n) :=
  (mem_homDeg_degAb f _).2 (Or.inl rfl)

open ZeroObject in
/-- The zero group, placed in degree `0`, is a zero object of `DegAb`. -/
theorem degAb_hasZeroObject : HasZeroObject DegAb := by
  refine ⟨⟨⟨(0 : AddCommGrpCat.{0}), 0⟩, ?_⟩⟩
  have hz := isZero_zero AddCommGrpCat.{0}
  exact ⟨fun Z => ⟨⟨⟨0⟩, fun f => hz.eq_of_src (Y := Z.G) f 0⟩⟩,
    fun Z => ⟨⟨⟨0⟩, fun f => hz.eq_of_tgt (Y := Z.G) f 0⟩⟩⟩

/-- The direct sums of `AddCommGrpCat`, placed in degree `0`, are direct sums in `DegAb`. -/
theorem degAb_exists_bicone (X Y : DegAb) : ∃ b : BinaryBicone X Y, Nonempty b.IsBilimit := by
  let b : BinaryBicone X Y :=
    { pt := ⟨X.G ⊞ Y.G, 0⟩
      fst := (biprod.fst : X.G ⊞ Y.G ⟶ X.G)
      snd := (biprod.snd : X.G ⊞ Y.G ⟶ Y.G)
      inl := (biprod.inl : X.G ⟶ X.G ⊞ Y.G)
      inr := (biprod.inr : Y.G ⟶ X.G ⊞ Y.G)
      inl_fst := by exact biprod.inl_fst (X := X.G) (Y := Y.G)
      inl_snd := by exact biprod.inl_snd (X := X.G) (Y := Y.G)
      inr_fst := by exact biprod.inr_fst (X := X.G) (Y := Y.G)
      inr_snd := by exact biprod.inr_snd (X := X.G) (Y := Y.G) }
  exact ⟨b, ⟨isBinaryBilimitOfTotal b (biprod.total (X := X.G) (Y := Y.G))⟩⟩

/-- Example: `DegAb` is graded additive as printed: it has a zero object and direct sums, and
every morphism is homogeneous. -/
theorem degAb_hasHomogeneousBiproducts : HasHomogeneousBiproducts DegAb := by
  refine ⟨degAb_hasZeroObject, fun X Y => ?_⟩
  obtain ⟨b, hb⟩ := degAb_exists_bicone X Y
  exact ⟨b, hb, ⟨_, degAb_mem _⟩, ⟨_, degAb_mem _⟩, ⟨_, degAb_mem _⟩, ⟨_, degAb_mem _⟩⟩

/-- Example (the printed notion is strictly weaker than degree `0`): there are a graded additive
category and objects `X`, `Y` in it with no direct sum whose four maps all have degree `0`: in
`DegAb`, `ℤ` in degree `0` and `ℤ` in degree `1`. -/
theorem exists_hasHomogeneousBiproducts_no_degree_zero_bicone :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : GradedPreadditive C),
      HasHomogeneousBiproducts C ∧ ∃ X Y : C, ¬ ∃ b : BinaryBicone X Y,
        Nonempty b.IsBilimit ∧ b.fst ∈ homDeg b.pt X 0 ∧ b.snd ∈ homDeg b.pt Y 0 ∧
          b.inl ∈ homDeg X b.pt 0 ∧ b.inr ∈ homDeg Y b.pt 0 := by
  refine ⟨DegAb, inferInstance, inferInstance, inferInstance,
    ⟨degAb_hasZeroObject, fun X Y => ?_⟩, ⟨AddCommGrpCat.of ℤ, 0⟩, ⟨AddCommGrpCat.of ℤ, 1⟩, ?_⟩
  · obtain ⟨b, hb⟩ := degAb_exists_bicone X Y
    exact ⟨b, hb, ⟨_, degAb_mem _⟩, ⟨_, degAb_mem _⟩, ⟨_, degAb_mem _⟩, ⟨_, degAb_mem _⟩⟩
  rintro ⟨b, -, -, -, h3, h4⟩
  rw [mem_homDeg_degAb] at h3 h4
  rcases h3 with h3 | h3
  · rcases h4 with h4 | h4
    · simp only at h3 h4; omega
    · exact degAb_id_ne_zero 1 (by rw [← b.inr_snd, h4, Limits.zero_comp])
  · exact degAb_id_ne_zero 0 (by rw [← b.inl_fst, h3, Limits.zero_comp])

/-- Example (degrees other than `0` are needed): some graded additive category has two objects
with no direct sum whose injections and projections all have degree `0`. -/
theorem exists_gradedAdditive_no_degree_zero_bicone :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : GradedAdditive C) (X Y : C),
      ¬ ∃ b : BinaryBicone X Y, Nonempty b.IsBilimit ∧ b.fst ∈ homDeg b.pt X 0 ∧
        b.snd ∈ homDeg b.pt Y 0 ∧ b.inl ∈ homDeg X b.pt 0 ∧ b.inr ∈ homDeg Y b.pt 0 := by
  obtain ⟨C, _, _, G, hC, X, Y, hXY⟩ := exists_hasHomogeneousBiproducts_no_degree_zero_bicone
  obtain ⟨A, rfl⟩ := gradedAdditive_iff_hasHomogeneousBiproducts.2 hC
  exact ⟨C, _, _, A, X, Y, hXY⟩

/-- Non-example (homogeneity is a real condition): no graded additive structure on the category
`TwoColour` has its grading, though it has a zero object and all direct sums. -/
theorem exists_bicones_not_gradedAdditive :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (G : GradedPreadditive C),
      HasZeroObject C ∧ (∀ X Y : C, ∃ b : BinaryBicone X Y, Nonempty b.IsBilimit) ∧
        ¬ ∃ A : GradedAdditive C, A.toGradedPreadditive = G :=
  ⟨TwoColour, inferInstance, inferInstance,
    { homDeg := TwoColour.deg
      isInternal := TwoColour.isInternal_deg
      id_mem := TwoColour.id_mem_deg
      comp_mem := TwoColour.comp_mem_deg },
    TwoColour.hasZeroObject, TwoColour.exists_bicone, fun ⟨A, hA⟩ =>
      TwoColour.not_exists_homogeneous_bicone (by
        have h := A.exists_bicone TwoColour.point TwoColour.point
        rw [hA] at h
        exact h)⟩

/-- The category `TwoColour` of pairs of integer matrices, graded by `TwoColour.deg`: the
first matrix of a morphism has degree `0`, the second the difference of the shifts. -/
instance twoColourGradedPreadditive : GradedPreadditive TwoColour where
  homDeg := TwoColour.deg
  isInternal := TwoColour.isInternal_deg
  id_mem := TwoColour.id_mem_deg
  comp_mem := TwoColour.comp_mem_deg

/-- Non-example (homogeneity of the injections and projections is a real condition): `TwoColour`
has a zero object and a direct sum of any two objects, and yet it is not graded additive, since
no direct sum of the one-point object with itself has homogeneous injections. -/
theorem twoColour_not_hasHomogeneousBiproducts :
    HasZeroObject TwoColour ∧ (∀ X Y : TwoColour, ∃ b : BinaryBicone X Y, Nonempty b.IsBilimit) ∧
      ¬ HasHomogeneousBiproducts TwoColour :=
  ⟨TwoColour.hasZeroObject, TwoColour.exists_bicone,
    fun h => TwoColour.not_exists_homogeneous_bicone (h.2 TwoColour.point TwoColour.point)⟩

/-- Non-example, without naming the model: a graded preadditive category with a zero object and
direct sums of all pairs of objects need not be graded additive. -/
theorem exists_bicones_not_hasHomogeneousBiproducts :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : GradedPreadditive C),
      HasZeroObject C ∧ (∀ X Y : C, ∃ b : BinaryBicone X Y, Nonempty b.IsBilimit) ∧
        ¬ HasHomogeneousBiproducts C :=
  ⟨TwoColour, inferInstance, inferInstance, inferInstance, twoColour_not_hasHomogeneousBiproducts⟩

/-- `⟨a⟩ ↦ ⟨2a⟩` on `ShiftZ 1`, the identity on hom groups. -/
def double : ShiftZ 1 ⥤ ShiftZ 1 where
  obj a := ⟨2 * a.n⟩
  map f := (f : ℤ)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `⟨a⟩ ↦ ⟨a + 1⟩` on `ShiftZ 1`, the identity on hom groups. -/
def translate : ShiftZ 1 ⥤ ShiftZ 1 where
  obj a := ⟨a.n + 1⟩
  map f := (f : ℤ)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Example: the translation `⟨a⟩ ↦ ⟨a + 1⟩` is a graded additive functor. -/
theorem translate_gradedAdditive : translate.GradedAdditive where
  map_add := rfl
  map_mem {a b s f} hf := by
    rw [mem_homDeg_shiftZ] at hf ⊢
    change s = 1 * ((b.n + 1) - (a.n + 1)) ∨ f = 0
    rcases hf with hf | hf
    · left; rw [hf]; ring
    · right; exact hf

/-- Non-instance: `⟨a⟩ ↦ ⟨2a⟩` is additive and sends homogeneous morphisms to homogeneous ones,
but doubles degrees, so it is not a graded additive functor. -/
theorem double_not_gradedAdditive : ¬ double.GradedAdditive := by
  intro h
  have h1 : gen (⟨0⟩ : ShiftZ 1) ⟨1⟩ ∈ homDeg _ _ 1 := by
    rw [mem_homDeg_shiftZ]; left; norm_num
  have h2 := h.map_mem h1
  rw [mem_homDeg_shiftZ] at h2
  change (1 : ℤ) = 1 * (2 * 1 - 2 * 0) ∨ gen (⟨0⟩ : ShiftZ 1) ⟨2⟩ = 0 at h2
  rcases h2 with h2 | h2
  · norm_num at h2
  · exact one_ne_zero (α := ℤ) h2

/-- Characterisation: morphisms of `Add-Cat` are additive, so they preserve zero morphisms. -/
theorem addCat_map_zero {A B : AddCat.{v, u}} (F : A ⟶ B) (X Y : A.carrier) :
    F.1.map (0 : X ⟶ Y) = 0 := by
  have := F.2
  exact F.1.map_zero X Y

/-- Degenerate: every object of `Add-Cat` has a zero object (the empty direct sum). -/
theorem addCat_hasZeroObject (A : AddCat.{v, u}) : HasZeroObject A.carrier :=
  inferInstance

/-- Degenerate: over the zero ring, an `R`-module in `C` is a zero object. -/
theorem moduleObject_isZero {R : Type} [Ring R] [Subsingleton R] {C : Type u} [Category.{v} C]
    [Preadditive C] (M : ModuleObject R C) : IsZero M.X := by
  rw [IsZero.iff_id_eq_zero]
  have h1 : M.act 1 = 𝟙 M.X := map_one M.act
  have h0 : M.act 0 = 0 := map_zero M.act
  rw [← h1, Subsingleton.elim (1 : R) 0, h0]

/-- A left `R`-module `M` as an `R`-module in abelian groups. -/
def ofModule (R : Type u) [Ring R] (M : Type u) [AddCommGroup M] [Module R M] :
    ModuleObject R AddCommGrpCat.{u} where
  X := AddCommGrpCat.of M
  act :=
    { toFun := fun r => AddCommGrpCat.ofHom (DistribSMul.toAddMonoidHom M r)
      map_one' := AddCommGrpCat.ext fun m => by
        exact one_smul R m
      map_mul' := fun r s => AddCommGrpCat.ext fun m => by
        exact mul_smul r s m
      map_zero' := AddCommGrpCat.ext fun m => by
        exact zero_smul R m
      map_add' := fun r s => AddCommGrpCat.ext fun m => by
        exact add_smul r s m }

/-- Agreement: `R`-modules in abelian groups are left `R`-modules: `(rs) · m = r · (s · m)`
(composition in `End` is `∘`, so the action is on the left). -/
theorem ofModule_act_mul (R : Type u) [Ring R] (M : Type u) [AddCommGroup M] [Module R M]
    (r s : R) (m : M) : ((ofModule R M).act (r * s)).hom m = r • s • m := by
  exact mul_smul r s m

/-- Model: the graded lines `ℤ{n}` (`ShiftZ 1`) form a graded preadditive category,
`Hom(ℤ{a}, ℤ{b}) = ℤ` concentrated in degree `b − a` (the full subcategory of Lauda's
`Bim*(ℤ, ℤ)` on the shifts of `ℤ`). -/
def shiftZ_gradedPreadditive : GradedPreadditive (ShiftZ 1) := inferInstance

/-- Model: `Ab`, abelian groups with finite direct sums, as an object of `Add-Cat`. -/
def ab : AddCat.{u, u + 1} := ⟨AddCommGrpCat.{u}⟩

/-- Model: the `ℚ`-module `ℚ²` as a `ℚ`-module object in `Ab` (Rouquier's `M` with
`A → End(M)`, here `ℚ → End(ℚ²)`). -/
def qSquare : ModuleObject ℚ AddCommGrpCat.{0} := ofModule ℚ (Fin 2 → ℚ)

namespace GrFreeModel

open scoped Classical

noncomputable section

/-- Graded free abelian groups of finite rank: finite families of degrees, integer matrices
(the additive closure `Mat_ (ShiftZ 1)`; `⟨a⟩` is `ℤ` placed in degree `a`). -/
abbrev GrFree : Type 1 := Mat_ (ShiftZ 1)

/-- The degree `b - a` of a matrix entry from a generator of degree `a` to one of degree `b`. -/
def edeg {M N : GrFree} (i : M.ι) (j : N.ι) : ℤ := 1 * ((N.X j).n - (M.X i).n)

/-- The matrix of `GrFree` with integer entries `m`. -/
def mk {M N : GrFree} (m : M.ι → N.ι → ℤ) : M ⟶ N := fun i j => (m i j : ℤ)

theorem mk_comp {M N K : GrFree} (m : M.ι → N.ι → ℤ) (m' : N.ι → K.ι → ℤ) :
    mk m ≫ mk m' = mk (fun i k => ∑ j, m i j * m' j k) :=
  Mat_.hom_ext _ _ fun i k => by rw [Mat_.comp_apply]; rfl

theorem mk_add {M N : GrFree} (m m' : M.ι → N.ι → ℤ) : mk m + mk m' = mk (m + m') :=
  Mat_.hom_ext _ _ fun i j => by rw [Mat_.add_apply]; rfl

theorem id_eq_mk (M : GrFree) : 𝟙 M = mk (fun i j => if i = j then 1 else 0) :=
  Mat_.hom_ext _ _ fun i j => by
    by_cases h : i = j
    · subst h; rw [Mat_.id_apply_self]; simp only [mk, if_true]; rfl
    · rw [Mat_.id_apply_of_ne _ _ _ h]; simp only [mk, h, if_false]

/-- The entry `(i, j)` of a matrix, as an additive map. -/
def evalHom {M N : GrFree} (i : M.ι) (j : N.ι) : (M ⟶ N) →+ (M.X i ⟶ N.X j) where
  toFun f := f i j
  map_zero' := rfl
  map_add' f g := Mat_.add_apply f g i j

/-- `Hom^s(M, N)`: the matrices whose non-zero entries all have degree `s`. -/
def homDegFree (M N : GrFree) (s : ℤ) : AddSubgroup (M ⟶ N) where
  carrier := {f | ∀ i j, s = edeg i j ∨ f i j = 0}
  zero_mem' := fun _ _ => Or.inr rfl
  add_mem' {f g} hf hg i j := by
    rcases hf i j with h | h
    · exact Or.inl h
    rcases hg i j with h' | h'
    · exact Or.inl h'
    · right; rw [Mat_.add_apply, h, h']; rfl
  neg_mem' {f} hf i j := by
    rcases hf i j with h | h
    · exact Or.inl h
    · right
      change evalHom i j (-f) = 0
      rw [map_neg]; change -(f i j) = 0; rw [h]; rfl

/-- The degree-`t` part of a matrix: its entries of degree `t`, the others set to `0`. -/
def projHom {M N : GrFree} (t : ℤ) : (M ⟶ N) →+ (M ⟶ N) where
  toFun f i j := if edeg i j = t then f i j else 0
  map_zero' := Mat_.hom_ext _ _ fun i j => by
    change (if edeg i j = t then (0 : ℤ) else 0) = 0; simp
  map_add' f g := Mat_.hom_ext _ _ fun i j => by
    rw [Mat_.add_apply]
    change (if edeg i j = t then (f i j + g i j : ℤ) else 0) =
      (if edeg i j = t then (f i j : ℤ) else 0) + (if edeg i j = t then (g i j : ℤ) else 0)
    split_ifs <;> simp

theorem projHom_mem {M N : GrFree} (t : ℤ) (f : M ⟶ N) : projHom t f ∈ homDegFree M N t :=
  fun i j => by
    by_cases h : edeg i j = t
    · exact Or.inl h.symm
    · right; change (if edeg i j = t then (f i j : ℤ) else 0) = 0; simp [h]

theorem projHom_of_mem {M N : GrFree} {s t : ℤ} {f : M ⟶ N} (hf : f ∈ homDegFree M N s) :
    projHom t f = if s = t then f else 0 := by
  refine Mat_.hom_ext _ _ fun i j => ?_
  change (if edeg i j = t then (f i j : ℤ) else 0) = _
  rcases hf i j with h | h
  · subst h
    by_cases hst : edeg i j = t
    · simp only [hst, if_true]
    · simp only [hst, if_false]; rfl
  · split_ifs <;> simp only [h] <;> rfl

theorem component_eq {M N : GrFree} (x : DirectSum ℤ fun s => homDegFree M N s) (t : ℤ) :
    ((x t : homDegFree M N t) : M ⟶ N) = projHom t (DirectSum.coeAddMonoidHom _ x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of s y =>
    rw [DirectSum.coeAddMonoidHom_of, projHom_of_mem y.2]
    by_cases h : s = t
    · subst h; rw [DirectSum.of_eq_same, if_pos rfl]
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), if_neg h]; rfl
  | add x y hx hy => rw [DirectSum.add_apply, AddSubgroup.coe_add, hx, hy, map_add, map_add]

theorem isInternal_homDegFree (M N : GrFree) : DirectSum.IsInternal (homDegFree M N) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => DFinsupp.ext fun t => Subtype.ext ?_,
    fun f => ?_⟩
  · rw [component_eq, hx, map_zero]; rfl
  · let S : Finset ℤ := Finset.univ.image fun p : M.ι × N.ι => edeg p.1 p.2
    refine ⟨∑ t ∈ S, DirectSum.of (fun s => homDegFree M N s) t ⟨_, projHom_mem t f⟩, ?_⟩
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    refine Mat_.hom_ext _ _ fun i j => ?_
    refine (map_sum (evalHom i j) (fun t => projHom t f) S).trans ?_
    change ∑ t ∈ S, (if edeg i j = t then (f i j : ℤ) else 0) = f i j
    rw [Finset.sum_ite_eq]
    rw [if_pos (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩)]

/-- The direct sum `M ⊕ N` in `GrFree`: the concatenated family of degrees. -/
abbrev sumObj (M N : GrFree) : GrFree := { ι := M.ι ⊕ N.ι, X := Sum.elim M.X N.X }

/-- The projection `M ⊕ N ⟶ M`. -/
def fstMap (M N : GrFree) : sumObj M N ⟶ M :=
  mk fun k i => Sum.elim (fun i' => if i' = i then 1 else 0) (fun _ => 0) k

/-- The projection `M ⊕ N ⟶ N`. -/
def sndMap (M N : GrFree) : sumObj M N ⟶ N :=
  mk fun k j => Sum.elim (fun _ => 0) (fun j' => if j' = j then 1 else 0) k

/-- The inclusion `M ⟶ M ⊕ N`. -/
def inlMap (M N : GrFree) : M ⟶ sumObj M N :=
  mk fun i k => Sum.elim (fun i' => if i = i' then 1 else 0) (fun _ => 0) k

/-- The inclusion `N ⟶ M ⊕ N`. -/
def inrMap (M N : GrFree) : N ⟶ sumObj M N :=
  mk fun j k => Sum.elim (fun _ => 0) (fun j' => if j = j' then 1 else 0) k

/-- The direct sum `M ⊕ N` in `GrFree`, with its inclusions and projections. -/
def bicone (M N : GrFree) : BinaryBicone M N where
  pt := sumObj M N
  fst := fstMap M N
  snd := sndMap M N
  inl := inlMap M N
  inr := inrMap M N
  inl_fst := by
    rw [inlMap, fstMap, mk_comp, id_eq_mk]; congr; funext i i'; simp [Fintype.sum_sum_type]
  inl_snd := by
    rw [inlMap, sndMap, mk_comp]; refine Mat_.hom_ext _ _ fun _ _ => ?_
    change ((∑ _, _ : ℤ)) = 0; simp [Fintype.sum_sum_type]
  inr_fst := by
    rw [inrMap, fstMap, mk_comp]; refine Mat_.hom_ext _ _ fun _ _ => ?_
    change ((∑ _, _ : ℤ)) = 0; simp [Fintype.sum_sum_type]
  inr_snd := by
    rw [inrMap, sndMap, mk_comp, id_eq_mk]; congr; funext j j'; simp [Fintype.sum_sum_type]

/-- `M ⊕ N` is a biproduct: `fst ≫ inl + snd ≫ inr = 𝟙`. -/
def bicone_isBilimit (M N : GrFree) : (bicone M N).IsBilimit :=
  isBinaryBilimitOfTotal _ (by
    change fstMap M N ≫ inlMap M N + sndMap M N ≫ inrMap M N = 𝟙 (sumObj M N)
    rw [fstMap, inlMap, sndMap, inrMap, mk_comp, mk_comp, mk_add, id_eq_mk]
    congr; funext k k'
    cases k <;> cases k' <;> simp [eq_comm])

/-- Inhabitant: `GrFree = Mat_ (ShiftZ 1)`, graded free abelian groups of finite rank with all
integer matrices, is a graded preadditive category: a matrix is the sum of its homogeneous parts
(entry `⟨a⟩ → ⟨b⟩` of degree `b - a`), uniquely; identities have degree `0` and degrees add.
Catalogue: qt-def-graded-preadditive-category. -/
abbrev gradedFree_gradedPreadditive_prepWitness : GradedPreadditive GrFree where
  homDeg := homDegFree
  isInternal := isInternal_homDegFree
  id_mem M i j := by
    rw [id_eq_mk]
    by_cases h : i = j
    · subst h; left; simp [edeg]
    · right; change (if i = j then (1 : ℤ) else 0) = 0; simp [h]
  comp_mem {M N K s t f g} hf hg i k := by
    rw [Mat_.comp_apply]
    by_cases hst : s + t = edeg i k
    · exact Or.inl hst
    right
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases hf i j with h | h
    · rcases hg j k with h' | h'
      · exact absurd (by rw [h, h']; simp only [edeg]; ring) hst
      · rw [h', comp_zero]
    · rw [h, zero_comp]

attribute [local instance] gradedFree_gradedPreadditive_prepWitness

theorem mk_mem_homDeg {M N : GrFree} (m : M.ι → N.ι → ℤ) (s : ℤ) :
    mk m ∈ homDeg M N s ↔ ∀ i j, s = edeg i j ∨ m i j = 0 := Iff.rfl

theorem fstMap_mem (M N : GrFree) : fstMap M N ∈ homDeg (sumObj M N) M 0 :=
  (mk_mem_homDeg _ _).2 fun a b => by
    cases a with
    | inl i => by_cases h : i = b <;> simp [h, edeg]
    | inr j => simp

theorem sndMap_mem (M N : GrFree) : sndMap M N ∈ homDeg (sumObj M N) N 0 :=
  (mk_mem_homDeg _ _).2 fun a b => by
    cases a with
    | inl i => simp
    | inr j => by_cases h : j = b <;> simp [h, edeg]

theorem inlMap_mem (M N : GrFree) : inlMap M N ∈ homDeg M (sumObj M N) 0 :=
  (mk_mem_homDeg _ _).2 fun a b => by
    cases b with
    | inl i => by_cases h : a = i <;> simp [h, edeg]
    | inr j => simp

theorem inrMap_mem (M N : GrFree) : inrMap M N ∈ homDeg N (sumObj M N) 0 :=
  (mk_mem_homDeg _ _).2 fun a b => by
    cases b with
    | inl i => simp
    | inr j => by_cases h : a = j <;> simp [h, edeg]

/-- Inhabitant: `GrFree` is a graded additive category: the empty family is a zero object, and
`M ⊕ N` (concatenated degrees) is a direct sum with degree-`0` structure maps.
Catalogue: qt-def-graded-additive-category. -/
abbrev gradedFree_gradedAdditive_prepWitness : GradedAdditive GrFree where
  hasZeroObject := ⟨⟨_, mat_isZero_empty _⟩⟩
  exists_bicone M N := ⟨bicone M N, ⟨bicone_isBilimit M N⟩, ⟨0, fstMap_mem M N⟩,
    ⟨0, sndMap_mem M N⟩, ⟨0, inlMap_mem M N⟩, ⟨0, inrMap_mem M N⟩⟩

attribute [local instance] gradedFree_gradedAdditive_prepWitness

/-- `GrFree` has translation: `M{m}` shifts every generator by `m`, and the identity matrix
`M ⟶ M{m}` is an isomorphism of degree `m`. -/
theorem gradedFree_hasTranslation : HasTranslation GrFree := by
  intro M m
  let Mm : GrFree := { ι := M.ι, X := fun i => ⟨(M.X i).n + m⟩ }
  refine ⟨Mm, ⟨mk (M := M) (N := Mm) fun i j => if i = j then 1 else 0,
    mk (M := Mm) (N := M) fun i j => if i = j then 1 else 0, ?_, ?_⟩, ?_⟩
  · rw [mk_comp, id_eq_mk]; congr; funext i k; simp
  · rw [mk_comp, id_eq_mk]; congr; funext i k; simp
  · refine (mk_mem_homDeg _ _).2 fun i j => ?_
    by_cases h : i = j
    · subst h; left; simp [edeg, Mm]
    · right; change (if i = j then (1 : ℤ) else 0) = 0; simp [h]

end

end GrFreeModel

/-- Agreement (pre-additive category): a `Preadditive` structure is an abelian group structure on
every hom set with composition additive in each variable (Bar-Natan's bilinear composition), and
`Ab` carries one. Catalogue: qt-def-preadditive-category. -/
theorem preadditive_agreement {C : Type u} [Category.{v} C] [Preadditive C] {X Y Z : C}
    (f f' : X ⟶ Y) (g g' : Y ⟶ Z) :
    (f + f') ≫ g = f ≫ g + f' ≫ g ∧ f ≫ (g + g') = f ≫ g + f ≫ g' ∧ f + f' = f' + f ∧
      Nonempty (Preadditive AddCommGrpCat.{u}) :=
  ⟨Preadditive.add_comp _ _ _ _ _ _, Preadditive.comp_add _ _ _ _ _ _, add_comm f f',
    ⟨inferInstance⟩⟩

/-- Agreement (formal `ℤ`-linear combinations): a morphism `Free.of ℤ X ⟶ Free.of ℤ Y` of
`Free ℤ C` is a finitely supported `ℤ`-combination of morphisms `X ⟶ Y` of `C`, composition is the
bilinear extension of `≫` on generators, and `Free ℤ C` is pre-additive.
Catalogue: qt-con-making-a-category-pre-additive-by-formal-z-linear-combinatio. -/
theorem free_agreement {C : Type u} [Category.{v} C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (m n : ℤ) :
    (Free.of ℤ X ⟶ Free.of ℤ Y) = ((X ⟶ Y) →₀ ℤ) ∧
    (Finsupp.single f m ≫ Finsupp.single g n : Free.of ℤ X ⟶ Free.of ℤ Z) =
      Finsupp.single (f ≫ g) (m * n) ∧ Nonempty (Preadditive (Free ℤ C)) :=
  ⟨rfl, Free.single_comp_single (R := ℤ) (C := C) f g m n, ⟨inferInstance⟩⟩

open MonoidalCategory in
/-- Agreement (enriched category): a `V`-category has hom objects `X ⟶[V] Y` of `V`, units
`𝟙_ V ⟶ (X ⟶[V] X)` and compositions `(X ⟶[V] Y) ⊗ (Y ⟶[V] Z) ⟶ (X ⟶[V] Z)` satisfying the unit
and associativity diagrams; over `V = Type v` this is exactly an ordinary category.
Catalogue: qt-def-enriched-category. -/
theorem enrichedCategory_agreement (V : Type (v + 1)) [Category.{v} V] [MonoidalCategory V]
    (C : Type u) [EnrichedCategory V C] (W X Y Z : C) :
    (λ_ (X ⟶[V] Y)).inv ≫ eId V X ▷ _ ≫ eComp V X X Y = 𝟙 (X ⟶[V] Y) ∧
    (ρ_ (X ⟶[V] Y)).inv ≫ _ ◁ eId V Y ≫ eComp V X Y Y = 𝟙 (X ⟶[V] Y) ∧
    (α_ _ _ _).inv ≫ eComp V W X Y ▷ _ ≫ eComp V W Y Z = _ ◁ eComp V X Y Z ≫ eComp V W X Z ∧
    Nonempty (EnrichedCategory (Type v) C ≃ Category.{v} C) :=
  ⟨e_id_comp V X Y, e_comp_id V X Y, e_assoc V W X Y Z, ⟨enrichedCategoryTypeEquivCategory C⟩⟩

open scoped CategoryTheory.CommRingObj in
/-- Agreement (commutative ring object): the multiplication of a commutative ring object `Z` is
commutative as an identity of morphisms, `β ≫ μ = μ`, and the ring axioms hold as identities
between morphisms into `Z` (distributivity both sides, commutativity), not merely pointwise.
Catalogue: qt-def-ring-object. -/
theorem commRingObj_agreement {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [BraidedCategory C] (Z : C) [CommRingObj Z] :
    (β_ Z Z).hom ≫ MonObj.mul = MonObj.mul ∧
      ∀ (X : C) (a b c : X ⟶ Z),
        a * (b + c) = a * b + a * c ∧ (a + b) * c = a * c + b * c ∧ a * b = b * a :=
  ⟨IsCommMonObj.mul_comm Z, fun _ a b c => ⟨mul_add a b c, add_mul a b c, mul_comm a b⟩⟩

/-- Example (identities have degree `0`): abelian groups, every homomorphism in degree `0`, carry
a graded pre-additive structure. A grading with identities in degree `1` would put `𝟙 = 𝟙 ≫ 𝟙` in
degrees `1` and `2` at once, forcing `𝟙 = 0`, so `Ab` (where `𝟙 ℤ ≠ 0`) would carry none.
Catalogue: qt-def-graded-preadditive-category. -/
theorem addCommGrp_gradedPreadditive : Nonempty (GradedPreadditive AddCommGrpCat.{u}) :=
  ⟨inferInstance⟩

/-- Characterisation (equation 5.1 as images): a graded additive functor is additive, and the
image of `Hom^s(X, Y)` under the additive map `F : Hom(X, Y) →+ Hom(FX, FY)` lies in
`Hom^s(FX, FY)`. Catalogue: qt-def-graded-additive-functor. -/
theorem gradedAdditive_map_homDeg_le {C : Type u} [Category.{v} C] [Preadditive C]
    [GradedPreadditive C] {D : Type u} [Category.{v} D] [Preadditive D] [GradedPreadditive D]
    (F : C ⥤ D) [F.GradedAdditive] (X Y : C) (s : ℤ) :
    (homDeg X Y s).map F.mapAddHom ≤ homDeg (F.obj X) (F.obj Y) s := by
  rintro _ ⟨f, hf, rfl⟩
  exact Functor.GradedAdditive.map_mem hf

/-- Characterisation: the objects of `Add-Cat` are additive, not merely pre-additive: every pair
pair `f 0, f 1` has a direct sum `⨁ f`, with `ι 0 ≫ π 0 = 𝟙` and `ι 0 ≫ π 1 = 0`.
Catalogue: qt-con-the-monoidal-category-add-cat-of-additive-categories. -/
theorem addCat_biproduct (A : AddCat.{v, u}) (f : Fin 2 → A.carrier) :
    biproduct.ι f 0 ≫ biproduct.π f 0 = 𝟙 (f 0) ∧ biproduct.ι f 0 ≫ biproduct.π f 1 = 0 :=
  ⟨biproduct.ι_π_self f 0, biproduct.ι_π_ne f Fin.zero_ne_one⟩

/-- Characterisation: the action of an `R`-module in `C` is a ring morphism `R → End X`, hence
additive: `r + s` acts as the sum of the actions of `r` and `s`.
Catalogue: qt-def-module-object-in-a-category. -/
theorem moduleObject_act_add {R : Type} [Ring R] {C : Type u} [Category.{v} C] [Preadditive C]
    (M : ModuleObject R C) (r s : R) :
    M.act.toAddMonoidHom (r + s) = M.act r + M.act s :=
  map_add M.act.toAddMonoidHom r s

/-- The square `f ↦ f * f` on the hom groups of `ShiftZ 1`, the identity on objects. -/
def square : ShiftZ 1 ⥤ ShiftZ 1 where
  obj a := a
  map f := Int.mul f f
  map_id _ := rfl
  map_comp f g := by
    show Int.mul (Int.mul f g) (Int.mul f g) = Int.mul (Int.mul f f) (Int.mul g g)
    exact mul_mul_mul_comm (G := ℤ) _ _ _ _

/-- The square respects degrees: it sends a morphism of degree `s` to a morphism of degree `s`. -/
theorem square_map_mem {a b : ShiftZ 1} {s : ℤ} {f : a ⟶ b} (hf : f ∈ homDeg a b s) :
    square.map f ∈ homDeg (square.obj a) (square.obj b) s := by
  rw [mem_homDeg_shiftZ] at hf ⊢
  rcases hf with hf | hf
  · exact Or.inl hf
  · right
    rw [hf]
    rfl

/-- Non-instance (the additive half): the square respects degrees (`square_map_mem`), but
`(1 + 1)² ≠ 1² + 1²`: it is not additive, so it is not a graded additive functor. -/
theorem square_not_gradedAdditive : ¬ square.GradedAdditive := by
  intro h
  have h1 : square.map (gen (⟨0⟩ : ShiftZ 1) ⟨0⟩ + gen ⟨0⟩ ⟨0⟩) =
      square.map (gen ⟨0⟩ ⟨0⟩) + square.map (gen ⟨0⟩ ⟨0⟩) := h.map_add
  have h2 : Int.mul (1 + 1) (1 + 1) = Int.mul 1 1 + Int.mul 1 1 := h1
  exact absurd h2 (by decide)

/-- A graded additive functor preserves the zero object. -/
theorem gradedAdditive_isZero_obj {C : Type u} [Category.{v} C] [Preadditive C]
    [GradedPreadditive C] {D : Type u} [Category.{v} D] [Preadditive D] [GradedPreadditive D]
    (F : C ⥤ D) [F.GradedAdditive] {X : C} (hX : IsZero X) : IsZero (F.obj X) :=
  F.map_isZero hX

/-- A graded additive functor preserves direct sums, with the degrees of their maps: the image of
a direct sum of `X` and `Y` is a direct sum of `F X` and `F Y`, and the image of a projection or
an injection that is homogeneous of degree `s` is homogeneous of degree `s`. -/
theorem gradedAdditive_mapBinaryBicone {C : Type u} [Category.{v} C] [Preadditive C]
    [GradedPreadditive C] {D : Type u} [Category.{v} D] [Preadditive D] [GradedPreadditive D]
    (F : C ⥤ D) [F.GradedAdditive] {X Y : C} (b : BinaryBicone X Y) (hb : b.IsBilimit) :
    Nonempty (F.mapBinaryBicone b).IsBilimit ∧
      (∀ s, b.fst ∈ homDeg b.pt X s → (F.mapBinaryBicone b).fst ∈ homDeg _ _ s) ∧
      (∀ s, b.snd ∈ homDeg b.pt Y s → (F.mapBinaryBicone b).snd ∈ homDeg _ _ s) ∧
      (∀ s, b.inl ∈ homDeg X b.pt s → (F.mapBinaryBicone b).inl ∈ homDeg _ _ s) ∧
      ∀ s, b.inr ∈ homDeg Y b.pt s → (F.mapBinaryBicone b).inr ∈ homDeg _ _ s := by
  have : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBiproducts F
  exact ⟨PreservesBinaryBiproduct.preserves hb, fun _ h => Functor.GradedAdditive.map_mem h,
    fun _ h => Functor.GradedAdditive.map_mem h, fun _ h => Functor.GradedAdditive.map_mem h,
    fun _ h => Functor.GradedAdditive.map_mem h⟩

/-- The source's notion back: on a category with direct sums, a functor that preserves zero
morphisms (as a functor that preserves the zero object does) is graded additive exactly when it
preserves direct sums and sends the morphisms of degree `s` to morphisms of degree `s`. -/
theorem gradedAdditive_iff_preservesBinaryBiproducts {C : Type u} [Category.{v} C]
    [Preadditive C] [GradedPreadditive C] {D : Type u} [Category.{v} D] [Preadditive D]
    [GradedPreadditive D] [HasBinaryBiproducts C] (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    F.GradedAdditive ↔ PreservesBinaryBiproducts F ∧
      ∀ (X Y : C) (s : ℤ) (f : X ⟶ Y), f ∈ homDeg X Y s →
        F.map f ∈ homDeg (F.obj X) (F.obj Y) s := by
  constructor
  · intro h
    exact ⟨preservesBinaryBiproducts_of_preservesBiproducts F,
      fun _ _ _ _ hf => Functor.GradedAdditive.map_mem hf⟩
  · rintro ⟨hb, hd⟩
    have hA : F.Additive := Functor.additive_of_preservesBinaryBiproducts F
    exact { map_mem := fun hf => hd _ _ _ _ hf }

end CategoryTheory.PreadditiveGradedSanity

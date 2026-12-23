import Canon.AlgebraicTopology.ModelCategory.Replacement
import Canon.AlgebraicTopology.ModelCategory.Replacement.Sanity
import Mathlib.CategoryTheory.Limits.Types.Coproducts

open CategoryTheory
open Limits HomotopicalAlgebra

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.ModelCategory.Replacement

section TruncatedSet

/-- Injective maps of types lift on the left against surjective ones. -/
theorem types_hasLiftingProperty
    {K L M N : Type} (j : K ⟶ L) (q : M ⟶ N)
    (hj : Function.Injective j) (hq : Function.Surjective q) :
    HasLiftingProperty j q := by
  refine ⟨fun {top bot} sq => ?_⟩
  have comm : ∀ k : K, q (top k) = bot (j k) := fun k => by
    simpa using ConcreteCategory.congr_hom sq.w k
  -- extend `top` along `j`, using a section of `q` away from the image of `j`
  let d : L → M :=
    Function.extend (⇑j) (fun k => top k) (fun l => Function.surjInv hq (bot l))
  have upper : ∀ k : K, d (j k) = top k := fun k =>
    hj.extend_apply (fun k => top k) (fun l => Function.surjInv hq (bot l)) k
  have lower : ∀ l : L, q (d l) = bot l := by
    intro l
    by_cases hl : ∃ k : K, j k = l
    · obtain ⟨k, rfl⟩ := hl
      rw [upper k, comm k]
    · have away : d l = Function.surjInv hq (bot l) :=
        Function.extend_apply' _ _ l hl
      rw [away]
      exact Function.surjInv_eq hq _
  refine ⟨⟨⟨TypeCat.ofHom d, ?_, ?_⟩⟩⟩
  · ext k
    exact upper k
  · ext l
    exact lower l

/-- When the target of `j` is empty, `j` lifts on the left against any map at all. -/
theorem types_hasLiftingProperty_of_isEmpty
    {K L M N : Type} (j : K ⟶ L) (q : M ⟶ N) [IsEmpty L] :
    HasLiftingProperty j q := by
  refine ⟨fun _ => ⟨⟨⟨TypeCat.ofHom fun l => isEmptyElim l, ?_, ?_⟩⟩⟩⟩
  · ext k
    exact isEmptyElim (j k)
  · ext l
    exact isEmptyElim l

/-- The weak equivalences of the (−1)-truncated model structure on `Type`. A map
`K ⟶ L` is one exactly when `K` and `L` are both nonempty or both empty. -/
abbrev truncWeakEquivalences :
    CategoryWithWeakEquivalences Type := ⟨fun K L _ => (Nonempty K ↔ Nonempty L)⟩

/-- The fibrations of the (−1)-truncated model structure, namely every surjection and
every map whose source is empty. -/
abbrev truncFibrations :
    CategoryWithFibrations Type := ⟨fun K _ k => IsEmpty K ∨ Function.Surjective k⟩

/-- The cofibrations of the (−1)-truncated model structure, namely the monomorphisms,
that is, the injections. -/
abbrev truncCofibrations :
    CategoryWithCofibrations Type := ⟨MorphismProperty.monomorphisms Type⟩

attribute [local instance]
  truncCofibrations truncFibrations truncWeakEquivalences

/-- What it means to be a (−1)-truncated weak equivalence. -/
theorem trunc_weakEquivalences_iff
    {K L : Type} (j : K ⟶ L) :
    weakEquivalences Type j ↔
      (Nonempty K ↔ Nonempty L) :=
  Iff.rfl

/-- What it means to be a (−1)-truncated fibration. -/
theorem trunc_fibrations_iff
    {K L : Type} (q : K ⟶ L) :
    fibrations Type q ↔
      IsEmpty K ∨ Function.Surjective q :=
  Iff.rfl

/-- Being a (−1)-truncated cofibration amounts to being injective. -/
theorem trunc_cofibrations_iff
    {K L : Type} (j : K ⟶ L) :
    cofibrations Type j ↔
      Function.Injective j :=
  mono_iff_injective j

/-- Trivial fibrations of the (−1)-truncated structure are surjective. -/
theorem trunc_surjective_of_trivialFibration
    {K L : Type} (q : K ⟶ L) (hq : trivialFibrations Type q) :
    Function.Surjective q := by
  rcases hq with ⟨fib, weq⟩
  refine ((trunc_fibrations_iff q).mp fib).elim (fun empt l => ?_) id
  obtain ⟨k⟩ := ((trunc_weakEquivalences_iff q).mp weq).mpr ⟨l⟩
  exact (empt.false k).elim

/-- Two-out-of-three for the (−1)-truncated weak equivalences. -/
instance trunc_twoOutOfThree :
    (weakEquivalences Type).HasTwoOutOfThreeProperty where
  comp_mem _ _ h₁ h₂ := Iff.trans h₁ h₂
  of_postcomp _ _ h₂ h₁₂ := Iff.trans h₁₂ (Iff.symm h₂)
  of_precomp _ _ h₁ h₁₂ := Iff.trans (Iff.symm h₁) h₁₂

/-- A retract of a (−1)-truncated weak equivalence is again one. -/
instance trunc_weakEquivalences_retracts :
    (weakEquivalences Type).IsStableUnderRetracts :=
  ⟨fun {_ _ _ _ _ _} ret weq =>
    ⟨fun ⟨k⟩ => ⟨ret.r.right ((weq.1 ⟨ret.i.left k⟩).some)⟩,
      fun ⟨l⟩ => ⟨ret.r.left ((weq.2 ⟨ret.i.right l⟩).some)⟩⟩⟩

/-- A retract of a (−1)-truncated fibration is again one. -/
instance trunc_fibrations_retracts :
    (fibrations Type).IsStableUnderRetracts :=
  ⟨fun {_ _ _ _ _ _} ret fib => by
    rcases fib with empt | surj
    · exact Or.inl ⟨fun k => empt.false (ret.i.left k)⟩
    · refine Or.inr fun l => ?_
      obtain ⟨m, hm⟩ := surj (ret.i.right l)
      have square := ConcreteCategory.congr_hom ret.r.w m
      have unit := ConcreteCategory.congr_hom ret.retract_right l
      simp only [Arrow.mk_hom, ConcreteCategory.comp_apply] at square unit
      refine ⟨ret.r.left m, ?_⟩
      rw [square, hm]
      exact unit⟩

/-- A retract of a (−1)-truncated cofibration is again one. -/
instance trunc_cofibrations_retracts :
    (cofibrations Type).IsStableUnderRetracts :=
  inferInstanceAs
    (MorphismProperty.monomorphisms Type).IsStableUnderRetracts

/-- Let `j : K ⟶ L` be injective, with `K` and `L` both nonempty or both empty. Then `j`
lifts on the left against all (−1)-truncated fibrations. -/
theorem trunc_hasLiftingProperty
    {K L M N : Type} (j : K ⟶ L) (q : M ⟶ N)
    (hj : Function.Injective j) (weq : Nonempty K ↔ Nonempty L)
    (fib : fibrations Type q) : HasLiftingProperty j q := by
  rcases isEmpty_or_nonempty L with _ | hL
  · exact types_hasLiftingProperty_of_isEmpty j q
  · obtain ⟨k⟩ := weq.mpr hL
    rcases (trunc_fibrations_iff q).mp fib with empt | surj
    · exact ⟨fun {top _} _ => (empt.false (top k)).elim⟩
    · exact types_hasLiftingProperty j q hj surj

/-- Axiom CM4a, the lifting of trivial cofibrations against fibrations. -/
theorem trunc_cm4a
    {K L M N : Type} (j : K ⟶ L) (q : M ⟶ N)
    [Cofibration j] [WeakEquivalence j] [Fibration q] :
    HasLiftingProperty j q :=
  trunc_hasLiftingProperty j q
    ((trunc_cofibrations_iff j).mp (mem_cofibrations j))
    ((trunc_weakEquivalences_iff j).mp (mem_weakEquivalences j))
    (mem_fibrations q)

/-- Axiom CM4b, the lifting of cofibrations against trivial fibrations. -/
theorem trunc_cm4b
    {K L M N : Type} (j : K ⟶ L) (q : M ⟶ N)
    [Cofibration j] [Fibration q] [WeakEquivalence q] :
    HasLiftingProperty j q :=
  types_hasLiftingProperty j q
    ((trunc_cofibrations_iff j).mp (mem_cofibrations j))
    (trunc_surjective_of_trivialFibration q
      ⟨mem_fibrations q, mem_weakEquivalences q⟩)

/-- Any `j : K ⟶ L` factors through a map `K ⊕ (K × L) ⟶ L`, given by `j` and the second
projection, and that map is a (−1)-truncated fibration. -/
theorem trunc_fibration_sumElim
    {K L : Type} (j : K ⟶ L) :
    fibrations Type
      (TypeCat.ofHom (Sum.elim (fun k => j k) (fun w : K × L => w.2))) := by
  rcases isEmpty_or_nonempty K with empt | ⟨⟨k⟩⟩
  · refine Or.inl ⟨?_⟩
    rintro (k | w)
    · exact empt.false k
    · exact empt.false w.1
  · refine Or.inr fun l => ?_
    exact ⟨Sum.inr (k, l), rfl⟩

/-- `K` has an element exactly when `K ⊕ (K × L)` has one. -/
theorem nonempty_sum_prod_iff {K L : Type} :
    Nonempty K ↔ Nonempty (K ⊕ (K × L)) :=
  ⟨fun ⟨k⟩ => ⟨Sum.inl k⟩, fun ⟨w⟩ => ⟨Sum.elim id Prod.fst w⟩⟩

/-- Axiom CM5a, factoring a map into a trivial cofibration and then a fibration. -/
instance trunc_cm5a : (trivialCofibrations Type).HasFactorization (fibrations Type) :=
  ⟨fun {K L} j => by
    refine ⟨⟨K ⊕ (K × L), TypeCat.ofHom Sum.inl,
      TypeCat.ofHom (Sum.elim (fun k => j k) (fun w => w.2)), ?_, ⟨?_, ?_⟩, ?_⟩⟩
    · ext
      rfl
    · exact (trunc_cofibrations_iff _).mpr Sum.inl_injective
    · exact nonempty_sum_prod_iff
    · exact trunc_fibration_sumElim j⟩

/-- Axiom CM5b, factoring a map into a cofibration and then a trivial fibration. -/
instance trunc_cm5b : (cofibrations Type).HasFactorization (trivialFibrations Type) :=
  ⟨fun {K L} j => by
    refine ⟨⟨K ⊕ L, TypeCat.ofHom Sum.inl,
      TypeCat.ofHom (Sum.elim (fun k => j k) id), ?_, ?_, ⟨?_, ?_⟩⟩⟩
    · ext
      rfl
    · exact (trunc_cofibrations_iff _).mpr Sum.inl_injective
    · exact Or.inr fun l => ⟨Sum.inr l, rfl⟩
    · exact ⟨fun ⟨w⟩ => ⟨Sum.elim (fun k => j k) id w⟩, fun ⟨l⟩ => ⟨Sum.inr l⟩⟩⟩

/-- `Type` with its (−1)-truncated model structure. The cofibrations are the injections; a map
`f : X ⟶ Y` is a weak equivalence when `Nonempty X ↔ Nonempty Y`; the fibrations are the
surjections together with the maps from the empty type
(Riehl–Verity, *Elements*, Example C.1.4). -/
abbrev truncModelCategory :
    ModelCategory Type where
  cm4a := trunc_cm4a
  cm4b := trunc_cm4b

attribute [local instance]
  truncModelCategory

/-- All objects are cofibrant for the (−1)-truncated model structure. -/
theorem trunc_isCofibrant (K : Type) : IsCofibrant K := by
  refine (isCofibrant_iff K).mpr ⟨(trunc_cofibrations_iff _).mpr ?_⟩
  intro k
  exact (initial.to (PEmpty : Type) k).elim

/-- The functor `A ↦ A × Bool`, which is the tensor `A ⊙ I` for `I = Bool`. -/
def boolCylinder :
    Type ⥤ Type where
  obj K := K × Bool
  map j := TypeCat.ofHom fun w => (j w.1, w.2)

/-- For `e : Bool`, the end `k ↦ (k, e)` of the cylinder. -/
def boolCylinderEnd (e : Bool) :
    𝟭 Type ⟶ boolCylinder where
  app K := TypeCat.ofHom fun k => (k, e)

/-- The cylinder's projection `A × Bool ⟶ A`, forgetting the Boolean. -/
def boolCylinderProj :
    boolCylinder ⟶ 𝟭 Type where
  app K := TypeCat.ofHom Prod.fst

/-- The two ends together, `i₀ + i₁ : K ⊔ K ⟶ K × Bool`, form a monomorphism, since the
map has a retraction. -/
theorem mono_boolCylinder (K : Type) :
    Mono (coprod.desc
      (TypeCat.ofHom fun k : K => (k, false)) (TypeCat.ofHom fun k : K => (k, true))) := by
  -- the retraction reads the Boolean to decide which summand to return to
  let back : K × Bool ⟶ coprod K K := TypeCat.ofHom fun w : K × Bool =>
    cond w.2 ((coprod.inr : K ⟶ coprod K K) w.1) ((coprod.inl : K ⟶ coprod K K) w.1)
  have atFalse : TypeCat.ofHom (fun k : K => (k, false)) ≫ back = coprod.inl := by
    ext k
    rfl
  have atTrue : TypeCat.ofHom (fun k : K => (k, true)) ≫ back = coprod.inr := by
    ext k
    rfl
  refine mono_of_mono_fac (?_ : _ ≫ back = 𝟙 _)
  apply coprod.hom_ext
  · rw [← Category.assoc, coprod.inl_desc, Category.comp_id, atFalse]
  · rw [← Category.assoc, coprod.inr_desc, Category.comp_id, atTrue]

/-- The map `i₀ + i₁ : K ⊔ K ⟶ K × Bool` is a (−1)-truncated cofibration. -/
theorem cofibration_boolCylinder (K : Type) : Cofibration
    (coprod.desc ((boolCylinderEnd false).app K) ((boolCylinderEnd true).app K)) := by
  refine ⟨?_⟩
  exact mono_boolCylinder K

/-- For the (−1)-truncated model structure on `Type`, the functor `A ↦ A × Bool` is a good
cylinder functor. It is the tensor `A ⊙ I` with `I = Bool`, a good cylinder of the unit; `i₀` and
`i₁` are the two ends, and `π` is the projection. Here `i₀ + i₁ : A ⊔ A ⟶ A × Bool` is injective,
while `π` is a weak equivalence that fails to be an isomorphism as soon as `A` is nonempty.
Original citation: May, Ponto, More Concise Algebraic Topology, Remark 15.5.10.
See more: Riehl, Homotopical categories, arXiv:1904.00886, Definition 3.3.4; May–Sigurdsson,
Parametrized Homotopy Theory, arXiv:math/0411656.
Catalogue: ht-con-comparison-map-cyl-i-from-a-good-cylinder-functor. -/
def boolGoodCylinderFunctor :
    GoodCylinderFunctor Type where
  I := boolCylinder
  i₀ := boolCylinderEnd false
  i₁ := boolCylinderEnd true
  π := boolCylinderProj
  i₀_π _ := rfl
  i₁_π _ := rfl
  weakEquivalence_π _ _ :=
    (weakEquivalence_iff _).mpr ⟨fun ⟨w⟩ => ⟨w.1⟩, fun ⟨k⟩ => ⟨(k, false)⟩⟩
  cofibration_i K _ := cofibration_boolCylinder K

/-- The unique map `Bool ⟶ Unit`; it is not injective, hence no cofibration. -/
def boolToUnit :
    (Bool : Type) ⟶ Unit :=
  TypeCat.ofHom fun _ => ()

/-- Lemma 15.5.6 applied to the non-injective map `Bool ⟶ Unit` yields this cofibrant
approximation. One takes `QX = Bool` and `qX = 𝟙`, then factors `f ∘ qX` as the cofibration
`Sum.inl : Bool ⟶ Bool ⊕ Unit` and the acyclic fibration `Bool ⊕ Unit ⟶ Unit`. The latter is `qY`,
which is not an isomorphism.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.5.5.
See more: Guillou–May, Enriched model categories and presheaf categories, arXiv:1110.3567, Remark
4.24; Rădulescu-Banu, Cofibrations in homotopy theory, arXiv:math/0610009, 6.1.
Catalogue: ht-def-cofibrant-approximation. -/
def boolToUnitCofibrantApproximation :
    CofibrantApproximation boolToUnit where
  QX := Bool
  QY := Bool ⊕ Unit
  map := TypeCat.ofHom Sum.inl
  qX := 𝟙 _
  qY := TypeCat.ofHom <| Sum.elim (fun _ => ()) id
  comm := by ext
  isCofibrant_QX :=
    trunc_isCofibrant Bool
  cofibration_map :=
    (cofibration_iff _).mpr <| (trunc_cofibrations_iff _).mpr Sum.inl_injective
  weakEquivalence_qX :=
    inferInstance
  weakEquivalence_qY :=
    (weakEquivalence_iff _).mpr ⟨fun _ => ⟨()⟩, fun _ => ⟨Sum.inr ()⟩⟩

/-- Take `W` to be the class of all maps. An injection `j : K ⟶ L` is then a W-cofibration
provided `K` and `L` are both nonempty or both empty. -/
theorem wCofibrations_top_of_injective
    {K L : Type} (j : K ⟶ L)
    (hj : Function.Injective j) (weq : Nonempty K ↔ Nonempty L) :
    wCofibrations (⊤ : MorphismProperty Type) j :=
  fun _ _ r hr => trunc_hasLiftingProperty j r hj weq hr.1

end TruncatedSet

section Colocalization

/-- In the W-resolution structure every map counts as a weak equivalence. -/
abbrev colocWeakEquivalences :
    CategoryWithWeakEquivalences Type := ⟨⊤⟩

/-- The W-resolution structure has as cofibrations the class `C_W` of W-cofibrations,
formed in the (−1)-truncated structure with `W` the class of all maps. -/
abbrev colocCofibrations :
    CategoryWithCofibrations Type := ⟨@wCofibrations Type _ truncModelCategory ⊤⟩

attribute [local instance]
  truncFibrations colocCofibrations colocWeakEquivalences

/-- Two-out-of-three holds for the class of all maps. -/
instance coloc_twoOutOfThree :
    (weakEquivalences Type).HasTwoOutOfThreeProperty :=
  inferInstanceAs
    (⊤ : MorphismProperty Type).HasTwoOutOfThreeProperty

/-- The class of all maps is closed under retracts. -/
instance coloc_weakEquivalences_retracts :
    (weakEquivalences Type).IsStableUnderRetracts :=
  ⟨fun _ _ => trivial⟩

/-- W-cofibrations are closed under retracts, being defined by a left lifting property. -/
instance coloc_cofibrations_retracts :
    (cofibrations Type).IsStableUnderRetracts :=
  inferInstanceAs
    (MorphismProperty.llp _).IsStableUnderRetracts

/-- Closure of the fibrations under retracts, as in the (−1)-truncated structure. -/
instance coloc_fibrations_retracts :
    (fibrations Type).IsStableUnderRetracts :=
  trunc_fibrations_retracts

/-- Axiom CM5a for the W-resolution structure, by the same factorization through
`K ⊕ (K × L)` as before. -/
instance coloc_cm5a : (trivialCofibrations Type).HasFactorization (fibrations Type) :=
  ⟨fun {K L} j => by
    refine ⟨⟨K ⊕ (K × L), TypeCat.ofHom Sum.inl,
      TypeCat.ofHom (Sum.elim (fun k => j k) (fun w => w.2)), ?_, ⟨?_, trivial⟩, ?_⟩⟩
    · ext
      rfl
    · exact wCofibrations_top_of_injective _ Sum.inl_injective nonempty_sum_prod_iff
    · exact trunc_fibration_sumElim j⟩

/-- Axiom CM5b for the W-resolution structure. The factorization through `K ⊕ (K × L)`
serves here too, since every map is a weak equivalence. -/
instance coloc_cm5b : (cofibrations Type).HasFactorization (trivialFibrations Type) :=
  ⟨fun {K L} j => by
    refine ⟨⟨K ⊕ (K × L), TypeCat.ofHom Sum.inl,
      TypeCat.ofHom (Sum.elim (fun k => j k) (fun w => w.2)), ?_, ?_, ⟨?_, trivial⟩⟩⟩
    · ext
      rfl
    · exact wCofibrations_top_of_injective _ Sum.inl_injective nonempty_sum_prod_iff
    · exact trunc_fibration_sumElim j⟩

/-- The W-resolution model structure on `Type` for `W` the class of all maps. All maps are weak
equivalences, the fibrations are the (−1)-truncated ones, and the cofibrations are the
W-cofibrations of the (−1)-truncated structure (helper for `topResolutionModelStructure`). -/
abbrev colocModelCategory :
    ModelCategory Type where
  cm4a k r _ _ _ :=
    mem_cofibrations k r ⟨mem_fibrations r, trivial⟩
  cm4b k r _ _ _ :=
    mem_cofibrations k r ⟨mem_fibrations r, trivial⟩

end Colocalization

section Resolution

attribute [local instance]
  truncModelCategory

/-- For `W` the class of all maps, the (−1)-truncated model structure on `Type` admits a
W-resolution (colocalization) model structure `(W, C_W, F)`; here `C_W` is the class of maps with
the left lifting property against all fibrations. The result is a new structure: `PEmpty ⟶ Unit`
is a weak equivalence in it, but not in the original one.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.1.4.
See more: Barthel–May–Riehl, Six model structures for DG-modules over DGAs, arXiv:1310.1159;
Balchin–Garner, Bousfield localisation and colocalisation of one-dimensional model structures,
arXiv:1801.02775, Theorem 38.
Catalogue: ht-def-colocalization-model-structure. -/
def topResolutionModelStructure :
    ResolutionModelStructure (⊤ : MorphismProperty Type) where
  modelCategory :=
    colocModelCategory
  weakEquivalences_eq := rfl
  cofibrations_eq := rfl
  fibrations_eq := rfl

/-- In the (−1)-truncated structure `PEmpty ⟶ Unit` is not a weak equivalence. Hence this structure
and its W-resolution for `W` all maps are different.
Catalogue: ht-def-colocalization-model-structure. -/
theorem not_weakEquivalences_pEmpty_unit : ¬ weakEquivalences Type
    (TypeCat.ofHom (fun k : PEmpty => k.elim) : PEmpty ⟶ Unit) := by
  intro weq
  exact (weq.2 ⟨()⟩).elim fun k => k.elim

end Resolution

end Replacement

end HT.Witnesses.AlgebraicTopology.ModelCategory

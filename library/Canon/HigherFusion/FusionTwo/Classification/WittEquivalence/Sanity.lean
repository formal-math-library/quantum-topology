import Canon.HigherFusion.FusionTwo.Classification.SVectNondegenerate
import Canon.HigherFusion.FusionTwo.Classification.WittEquivalence
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.SuperWittEquivalence
import Canon.Lemmas.FurtherNotions.WittEquivalence.Bimodule
import Canon.Lemmas.FurtherNotions.WittEquivalence.BraidedEquivalences
import Canon.Lemmas.FurtherNotions.WittEquivalence.Commutant
import Canon.Lemmas.FurtherNotions.WittEquivalence.Properties
import Canon.Lemmas.TensorCat.VecG.DirectSum
import Canon.Lemmas.TensorCat.VecG.Modularization

/-!
# Tests for nondegeneracy and Witt equivalence over a symmetric category

* Every braided multifusion category is nondegenerate over its Müger centre.  A category is
  nondegenerate over itself exactly when it is symmetric and multifusion, and only over such
  categories another one can be nondegenerate.
* The nondegenerate categories over super vector spaces are the objects of
  `HigherFusion.SVectNondegenerate`.
* Those over vector spaces are the braided fusion categories whose transparent objects are sums of
  copies of the unit.  The vector spaces graded by a finite abelian group are one exactly if the
  double braiding pairs the degrees without kernel, so the symmetric braiding makes them none.
  Forgetting a grading is no identification with the Müger centre of vector spaces.
* A nondegenerate category is a Witt equivalence from itself to itself, and a braided equivalence
  over `E` gives a Witt equivalence.
* A multifusion category is a Witt equivalence from its Drinfeld centre to the Müger centre of that.
  In particular the vector spaces graded by a finite abelian group `G` of invertible order are one
  from their centre to vector spaces.  They are none from vector spaces to vector spaces, unless `G`
  is trivial.
* Categories joined by a Witt equivalence over super vector spaces have the same class in the super
  Witt group: they are related by `TensorCat.IsSuperWittEquivalent`.
* A Witt equivalence from `A` to `B` is one from `B` to `A` for the reversed braidings.
* It is a monoidal bimodule over `A` and `B`.
* It is zero only over the zero category, its centre has no more isomorphisms between objects of `E`
  than `E`, and the identification of the two functors from `E` cannot be rescaled.
* If `A` reaches the whole centre, then `B` reaches no more of it than `E` does.  For a fusion
  category the objects of the centre that centralise `E` are the summands of the products of an
  object from `A` and one from `B`.
-/

namespace TensorCat.WittEquivalenceSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology HigherFusion
  FurtherTheory

universe w v v₁ v₂ v₃ u u₁ u₂ u₃

section SuperVectorSpaces

variable {k : Type u} [Field k]

theorem isNondegenerateOver_embedding (A : SVectNondegenerate k) :
    IsNondegenerateOver k A.embedding where
  isMultifusion := A.isFusion.toIsMultifusion
  linear := ⟨A.embedding_linear.1, A.embedding_linear.2.1⟩
  fullyFaithful := A.embedding_linear.2.2
  essImage_eq := A.essImage_embedding

variable {B : Type u} [Category.{u} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [BraidedCategory B] (e : (SuperVec k).1 ⥤ B) [e.Braided]

/-- A category that is nondegenerate over super vector spaces is fusion, so it is an object of
`HigherFusion.SVectNondegenerate`. -/
def toSVectNondegenerate (h : IsNondegenerateOver k e) : SVectNondegenerate k where
  carrier := B
  isFusion := by
    obtain ⟨hB, ⟨_, _⟩, ⟨_, _⟩, -⟩ := h
    have : IsFusion k (SuperVec k).1 := VecG.isFusion
    exact isFusion_of_fullyFaithful k hB e
  embedding := e
  embedding_linear := ⟨h.linear.1, h.linear.2, h.fullyFaithful⟩
  essImage_embedding := h.essImage_eq

theorem embedding_toSVectNondegenerate (h : IsNondegenerateOver k e) :
    (toSVectNondegenerate e h).embedding = e := rfl

end SuperVectorSpaces

section VectorSpaces

variable {k : Type u} [Field k]

theorem isNondegenerateOver_trivial_iff {B : Type u₁} [Category.{v₁} B] [Preadditive B]
    [Linear k B] [MonoidalCategory B] [BraidedCategory B] (e : VecG.Trivial k ⥤ B) [e.Braided]
    [e.Additive] [e.Linear k] :
    IsNondegenerateOver k e ↔ IsFusion k B ∧ HasTrivialMugerCenter B :=
  isNondegenerateOver_iff_hasTrivialMugerCenter VecG.exists_unit_sum e

variable {G : Type v} [CommGroup G]

theorem isNondegenerateOver_graded_iff [Finite G] (ζ : mulAbelianCocycles₃ G kˣ) :
    IsNondegenerateOver k (VecG.trivialInclusion ζ) ↔
      ∀ g : G, (∀ h : G, ζ.1.2 g h * ζ.1.2 h g = 1) → g = 1 :=
  VecG.isNondegenerateOver_trivialInclusion_iff ζ

theorem not_isNondegenerateOver_symmetric [Finite G] [Nontrivial G] :
    ¬ IsNondegenerateOver k (VecG.trivialInclusion (1 : mulAbelianCocycles₃ G kˣ)) := fun h => by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg ((isNondegenerateOver_graded_iff 1).mp h g fun _ => mul_one 1)

/-- The functor that forgets the grading of a graded vector space, for the symmetric braiding. -/
abbrev forgetGrading (k : Type u) [Field k] (G : Type v) [CommGroup G] :=
  VecG.pushforward (VecG.AbelianCocycleHom.one k (1 : G →* PUnit.{v + 1})).toCocycleHom

/-- Forgetting a nontrivial grading is no identification with the Müger centre of vector spaces:
the functor is faithful and reaches every vector space, and it is not full. -/
theorem not_isNondegenerateOver_forgetGrading [Nontrivial G] :
    ¬ IsNondegenerateOver k (forgetGrading k G) := fun h => by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have := h.fullyFaithful.1
  have := h.fullyFaithful.2
  let line (a : G) := VecG.single k (mulAbelianCocycles₃.toCocycle 1) a
  exact hg (VecG.single_iso_iff.mp
    ⟨(forgetGrading k G).preimageIso (X := line g) (Y := line 1) (Iso.refl _)⟩)

/-- The vector spaces graded by a finite abelian group of invertible order join their Drinfeld
centre to vector spaces. -/
theorem exists_isWittEquivalenceOver_graded [Fintype G] (hG : (Fintype.card G : k) ≠ 0)
    (ζ : mulAbelianCocycles₃ G kˣ) :
    ∃ (e : VecG.Trivial k ⥤ DrinfeldCenter (VecG k (mulAbelianCocycles₃.toCocycle ζ)))
      (_ : e.Braided) (α : 𝟭 (VecG.Trivial k) ⋙ e ≅ e ⋙ 𝟭 _),
      IsNondegenerateOver k e ∧ IsWittEquivalenceOver k e (𝟭 (VecG.Trivial k)) (𝟭 _) e α :=
  ⟨_, inferInstance, _, VecG.isWittEquivalenceOver_centre ζ hG⟩

/-- No actions make the vector spaces graded by a nontrivial group join vector spaces to vector
spaces: their Drinfeld centre is too large. -/
theorem not_isWittEquivalenceOver_graded [Nontrivial G] (ζ : mulAbelianCocycles₃ G kˣ)
    (L R : VecG.Trivial k ⥤ DrinfeldCenter (VecG k (mulAbelianCocycles₃.toCocycle ζ))) [L.Braided]
    [R.Monoidal] (α : 𝟭 (VecG.Trivial k) ⋙ R ≅ 𝟭 (VecG.Trivial k) ⋙ L) :
    ¬ IsWittEquivalenceOver k (𝟭 (VecG.Trivial k)) (𝟭 (VecG.Trivial k)) L R α :=
  VecG.not_isWittEquivalenceOver ζ L R α

end VectorSpaces

section Multifusion

variable {k : Type w} [Field k] {B : Type u₁} [Category.{v₁} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [BraidedCategory B]

theorem isNondegenerateOver_transparent (hB : IsMultifusion k B) :
    IsNondegenerateOver k (mugerCenter B).ι where
  isMultifusion := hB
  linear := ⟨inferInstance, inferInstance⟩
  fullyFaithful := ⟨inferInstance, inferInstance⟩
  essImage_eq := funext fun X => propext
    ⟨fun ⟨Y, ⟨i⟩⟩ => (mugerCenter B).prop_of_iso i Y.2, fun h => ⟨⟨X, h⟩, ⟨Iso.refl X⟩⟩⟩

theorem isNondegenerateOver_id_iff : IsNondegenerateOver k (𝟭 B) ↔
    IsMultifusion k B ∧ ∀ X Y : B, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _ where
  mp h := ⟨h.isMultifusion, fun X Y => centralize_of_essImage_eq h.essImage_eq X Y⟩
  mpr h :=
    { isMultifusion := h.1
      linear := ⟨inferInstance, inferInstance⟩
      fullyFaithful := ⟨inferInstance, inferInstance⟩
      essImage_eq := funext fun X => propext ⟨fun _ Y _ => h.2 X Y, fun _ => ⟨X, ⟨Iso.refl X⟩⟩⟩ }

variable {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E]

/-- Only over symmetric multifusion categories another one can be nondegenerate. -/
theorem isMultifusion_of_isNondegenerateOver {e : E ⥤ B} [e.Braided]
    (h : IsNondegenerateOver k e) :
    IsMultifusion k E ∧ ∀ X Y : E, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _ :=
  ⟨h.isMultifusion_source, h.braiding_comp_braiding⟩

/-- The identity Witt equivalence. -/
theorem exists_isWittEquivalenceOver_refl {e : E ⥤ B} [e.Braided] (h : IsNondegenerateOver k e) :
    ∃ α, IsWittEquivalenceOver k e e (DrinfeldCenter.ofBraided B)
      (DrinfeldCenter.ofReverseBraided B) α :=
  ⟨_, h.isWittEquivalenceOver_self⟩

/-- A braided equivalence that is compatible with the functors from `E` makes its target a Witt
equivalence. -/
theorem exists_isWittEquivalenceOver_of_equivalence {A : Type u₂} [Category.{v₂} A]
    [Preadditive A] [Linear k A] [MonoidalCategory A] [BraidedCategory A] {eA : E ⥤ A}
    [eA.Monoidal] {eB : E ⥤ B} [eB.Braided] (h : IsNondegenerateOver k eB) (F : A ⥤ B) [F.Braided]
    [F.Additive] [F.Linear k] [F.IsEquivalence] (i : eB ≅ eA ⋙ F) [NatTrans.IsMonoidal i.hom] :
    ∃ α, IsWittEquivalenceOver k eA eB (F ⋙ DrinfeldCenter.ofBraided B)
      (DrinfeldCenter.ofReverseBraided B) α :=
  h.exists_isWittEquivalenceOver F i

/-- The Drinfeld centre of `C` is Witt equivalent by `C` to its own Müger centre. -/
theorem exists_isWittEquivalenceOver_centre {C : Type u₂} [Category.{v₂} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (hC : IsMultifusion k C) (e : E ⥤ DrinfeldCenter C) [e.Braided] (h : IsNondegenerateOver k e) :
    ∃ α, IsWittEquivalenceOver k e (𝟭 E) (𝟭 (DrinfeldCenter C)) e α :=
  ⟨_, isWittEquivalenceOver_centre hC e h⟩

end Multifusion

section Properties

variable {k : Type w} [Field k] {E : Type u} [Category.{v} E] [MonoidalCategory E] {A : Type u₁}
  [Category.{v₁} A] [Preadditive A] [Linear k A] [MonoidalCategory A] [BraidedCategory A]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [BraidedCategory B] {C : Type u₃} [Category.{v₃} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {eA : E ⥤ A} [eA.Monoidal] {eB : E ⥤ B} [eB.Monoidal]
  {L : A ⥤ DrinfeldCenter C} [L.Braided] {R : B ⥤ DrinfeldCenter C} [R.Monoidal]
  {α : eB ⋙ R ≅ eA ⋙ L}

/-- Witt equivalences are symmetric, up to reversal of both braidings. -/
theorem exists_isWittEquivalenceOver_symm (h : IsWittEquivalenceOver k eA eB L R α) :
    ∃ hR : @Functor.Braided B _ _ (reverseBraiding B) (DrinfeldCenter C) _ _ _ R,
      @IsWittEquivalenceOver k _ E _ _ B _ _ _ _ (reverseBraiding B) A _ _ _ _ (reverseBraiding A)
        C _ _ _ _ eB _ eA _ R hR L _ α.symm :=
  ⟨_, h.reverse⟩

theorem nonempty_iso_of_centre (h : IsWittEquivalenceOver k eA eB L R α) {X Y : E}
    (i : L.obj (eA.obj X) ≅ L.obj (eA.obj Y)) : Nonempty (X ≅ Y) :=
  h.nonempty_iso i

theorem exists_not_isZero (h : IsWittEquivalenceOver k eA eB L R α) {X : E} (hX : ¬ IsZero X) :
    ∃ Z : C, ¬ IsZero Z :=
  not_forall.mp fun hC => hX (h.isZero hC X)

/-- An action of `A` that reaches the whole centre leaves no room for `B` outside `E`. -/
theorem essImage_right_le (h : IsWittEquivalenceOver k eA eB L R α) (hL : L.EssSurj) :
    R.essImage ≤ (eA ⋙ L).essImage :=
  h.essImage_right_le

/-- What centralises `E` in the centre of a fusion category are the summands of products from `A` and
`B`. -/
theorem centralizer_eq_summands [IsAlgClosed k] [CharZero k]
    (h : IsWittEquivalenceOver k eA eB L R α) (hC : IsFusion k C) (hA : IsMultifusion k A)
    (hB : IsMultifusion k B) (X : DrinfeldCenter C) :
    centralizer (eA ⋙ L).essImage X ↔ ∃ a b, Nonempty (Retract X (L.obj a ⊗ R.obj b)) :=
  (congrFun (h.centralizer_essImage hC hA hB) X).to_iff

theorem eq_one_of_rescaled (h : IsWittEquivalenceOver k eA eB L R α) (hC : ¬ IsZero (𝟙_ C))
    {α' : eB ⋙ R ≅ eA ⋙ L} (h' : IsWittEquivalenceOver k eA eB L R α') (c : k)
    (hc : ∀ X : E, (DrinfeldCenter.forget C).map (α'.hom.app X) =
      c • (DrinfeldCenter.forget C).map (α.hom.app X)) : c = 1 :=
  h.eq_one_of_smul hC h' c hc

end Properties

/-- Witt equivalences over super vector spaces preserve the class in the super Witt group. -/
theorem isSuperWittEquivalent {k : Type v} [Field k] [IsAlgClosed k] [CharZero k] {A : Type u₁}
    [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A] [BraidedCategory A]
    [IsFusion k A] {B : Type u₂} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
    [BraidedCategory B] [IsFusion k B] {C : Type u₃} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] {eA : (SuperVec k).1 ⥤ A} [eA.Braided] [eA.Additive] [eA.Linear k]
    [eA.Full] [eA.Faithful] {eB : (SuperVec k).1 ⥤ B} [eB.Braided] [eB.Additive] [eB.Linear k]
    [eB.Full] [eB.Faithful] {L : A ⥤ DrinfeldCenter C} [L.Braided] {R : B ⥤ DrinfeldCenter C}
    [R.Monoidal] {α : eB ⋙ R ≅ eA ⋙ L} (hA : IsNondegenerateOver k eA)
    (hB : IsNondegenerateOver k eB) (h : IsWittEquivalenceOver k eA eB L R α) :
    IsSuperWittEquivalent k eA eB :=
  h.isSuperWittEquivalent hA.essImage_eq hB.essImage_eq

/-- A Witt equivalence from `A` to `B` is a monoidal `A`-`B`-bimodule. -/
theorem exists_monoidalBimodule {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E]
    [MonoidalCategory E] {A B : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
    [MonoidalCategory A] [BraidedCategory A] [Category.{v} B] [Preadditive B] [Linear k B]
    [MonoidalCategory B] [BraidedCategory B] {C : LinearMonoidalCat.{w, v, u} k} {eA : E ⥤ A}
    [eA.Monoidal] {eB : E ⥤ B} [eB.Monoidal] {L : A ⥤ DrinfeldCenter C} [L.Braided]
    {R : B ⥤ DrinfeldCenter C} [R.Monoidal] {α : eB ⋙ R ≅ eA ⋙ L} (hA : IsMultifusion k A)
    (hB : IsMultifusion k B) (h : IsWittEquivalenceOver k eA eB L R α) :
    ∃ (S : MonoidalRightModule k A C) (T : MonoidalBimodule (braiding := ‹BraidedCategory B›) B S),
      S.functor = L ∧ @MonoidalRightModule.functor k _ B _ _ _ _ (reverseBraiding B) C
        T.toMonoidalRightModule = R :=
  h.exists_monoidalBimodule hA hB

end TensorCat.WittEquivalenceSanity

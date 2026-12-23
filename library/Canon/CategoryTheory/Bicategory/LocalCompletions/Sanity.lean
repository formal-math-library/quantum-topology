/-
Tests for the pair of the idempotent completion and the additive completion of a bicategory.
-/
import Canon.CategoryTheory.Bicategory.LocalCompletions
import Canon.Models.VecZ4Linear
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests for the completions of a bicategory

The pair `Bicategory.localCompletions B` holds the bicategory structures of the idempotent
completion and of the additive completion of `B`. The tests read off the data of the two
components: the Karoubi envelopes and the splitting of idempotents for the first, and for the
second the families of 1-morphisms, the matrices of 2-morphisms, the composite family over the
pairs of indices, the entries of the whiskerings, of the horizontal composite, of the unitors
and of the associators, and the direct sums. The closed tests are in the two completions of the
one-object bicategory of the vector spaces over `ℚ`, and in the additive completion of the
two-object `Vec_{ℤ/4}` over `𝔽₅`, where whiskering is the identity on scalars.
-/

namespace LocalCompletionsSanity

universe w v u

open CategoryTheory Bicategory Idempotents Limits

attribute [local instance] MonoidalSingleObj.homPreadditive

section General

variable {B : Type u} [Bicategory.{w, v} B]

/-- The first component of the pair is the idempotent completion of `B`. -/
theorem localCompletions_fst :
    (localCompletions B).1 = LocalIdempotentCompletion.bicategory :=
  rfl

/-- In the first component the 1-morphisms from `a` to `b` are the objects of the Karoubi
envelope of the category of 1-morphisms of `B`: the pairs of a 1-morphism and an idempotent
2-morphism on it. -/
theorem hom_fst (a b : LocalIdempotentCompletion B) :
    letI := (localCompletions B).1
    (a ⟶ b) = Karoubi (a.as ⟶ b.as) :=
  rfl

/-- In the first component the identity 1-morphism of `a` is the identity 1-morphism of `B`
with the identity idempotent, and the composite of `(f, e)` and `(g, e')` is `f ≫ g` with the
horizontal composite of the two idempotents. -/
theorem id_comp_fst {a b c : LocalIdempotentCompletion B} :
    letI := (localCompletions B).1
    ((𝟙 a : a ⟶ a).X = 𝟙 a.as ∧ (𝟙 a : a ⟶ a).p = 𝟙 (𝟙 a.as)) ∧
      ∀ (P : a ⟶ b) (Q : b ⟶ c), (P ≫ Q).X = P.X ≫ Q.X ∧ (P ≫ Q).p = P.p ▷ Q.X ≫ P.X ◁ Q.p :=
  ⟨⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩

/-- In the first component a 2-morphism from `(f, e)` to `(f', e')` is a 2-morphism `φ` of `B`
with `e ≫ φ = φ` and `φ ≫ e' = φ`, and the identity 2-morphism of `(f, e)` is `e`. -/
theorem hom_fst_comp {a b : LocalIdempotentCompletion B} :
    letI := (localCompletions B).1
    ∀ (P Q : a ⟶ b) (φ : P ⟶ Q), (P.p ≫ φ.f = φ.f ∧ φ.f ≫ Q.p = φ.f) ∧ (𝟙 P : P ⟶ P).f = P.p :=
  fun _ _ φ => ⟨⟨Karoubi.p_comp φ, Karoubi.comp_p φ⟩, rfl⟩

/-- In the first component every idempotent 2-morphism splits. -/
theorem isIdempotentComplete_fst (a b : LocalIdempotentCompletion B) :
    letI := (localCompletions B).1
    IsIdempotentComplete (a ⟶ b) :=
  LocalIdempotentCompletion.isIdempotentComplete a b

variable [∀ a b : B, Preadditive (a ⟶ b)] [∀ (a b c : B) (f : a ⟶ b), (precomp c f).Additive]
  [∀ (a b c : B) (g : b ⟶ c), (postcomp a g).Additive]

/-- The second component of the pair is the additive completion of `B`. -/
theorem localCompletions_snd : (localCompletions B).2 = localCompletions.additive :=
  rfl

/-- The additive completion is the bicategory `LocalMat` of the matrices of 2-morphisms of `B`,
whose additivity of whiskering is the class `WhiskeringAdditive`. -/
theorem localCompletions_snd_eq_localMat :
    haveI := whiskeringAdditive_of_additive_precomp_postcomp (B := B)
    (localCompletions B).2 = (LocalMat : Bicategory (LocalMatObj B)) :=
  rfl

/-- A 1-morphism of the additive completion of `B` is a finite family of 1-morphisms of `B`, a
formal direct sum. -/
theorem hom_snd (a b : LocalAdditiveCompletion B) : (a ⟶ b) = Mat_ (a.as ⟶ b.as) :=
  rfl

/-- A 2-morphism of the additive completion from `(fᵢ)` to `(f'ᵢ')` is a matrix of 2-morphisms
`fᵢ ⟶ f'ᵢ'` of `B`, and vertical composition is matrix multiplication. -/
theorem comp_apply {a b : LocalAdditiveCompletion B} {F F' F'' : a ⟶ b} (φ : F ⟶ F')
    (φ' : F' ⟶ F'') (i : F.ι) (k : F''.ι) :
    (F ⟶ F') = (∀ (i : F.ι) (j : F'.ι), F.X i ⟶ F'.X j) ∧
      (φ ≫ φ' : Mat_.Hom F F'') i k = ∑ j : F'.ι, φ i j ≫ φ' j k :=
  ⟨rfl, rfl⟩

/-- The identity 1-morphism of the additive completion is the one-member family of the identity
1-morphism of `B`. -/
theorem id_ι_X (a : LocalAdditiveCompletion B) :
    (𝟙 a : a ⟶ a).ι = Unit ∧ ∀ u : Unit, (𝟙 a : a ⟶ a).X u = 𝟙 a.as :=
  ⟨rfl, fun _ => rfl⟩

/-- The identity 1-morphism of the additive completion has exactly one summand. -/
theorem card_id_ι (a : LocalAdditiveCompletion B) : Fintype.card (𝟙 a : a ⟶ a).ι = 1 :=
  Fintype.card_unit

/-- The composite of two formal direct sums is indexed by the pairs of indices, and its member
at `(i, j)` is the composite of the `i`-th and the `j`-th summand. -/
theorem comp_ι_X {a b c : LocalAdditiveCompletion B} (F : a ⟶ b) (G : b ⟶ c) :
    (F ≫ G).ι = (F.ι × G.ι) ∧ ∀ x : F.ι × G.ι, (F ≫ G).X x = F.X x.1 ≫ G.X x.2 :=
  ⟨rfl, fun _ => rfl⟩

/-- The composite of a sum of `n` and a sum of `m` 1-morphisms has `n * m` summands. -/
theorem card_comp_ι {a b c : LocalAdditiveCompletion B} (F : a ⟶ b) (G : b ⟶ c) :
    Fintype.card (F ≫ G).ι = Fintype.card F.ι * Fintype.card G.ι :=
  Fintype.card_prod _ _

/-- Whiskering a matrix of 2-morphisms on the left by a formal sum `F`: the entry at
`((i, j), (i', j'))` is the horizontal composite of the `(i, i')` entry of the identity matrix of
`F` and the `(j, j')` entry of the matrix. -/
theorem whiskerLeft_apply {a b c : LocalAdditiveCompletion B} (F : a ⟶ b) {G G' : b ⟶ c}
    (ψ : G ⟶ G') (x : F.ι × G.ι) (y : F.ι × G'.ι) :
    (F ◁ ψ : Mat_.Hom (F ≫ G) (F ≫ G')) x y =
      (𝟙 F : Mat_.Hom F F) x.1 y.1 ▷ G.X x.2 ≫ F.X y.1 ◁ ψ x.2 y.2 :=
  rfl

/-- Whiskering a matrix of 2-morphisms on the right by a formal sum `G`. -/
theorem whiskerRight_apply {a b c : LocalAdditiveCompletion B} {F F' : a ⟶ b} (φ : F ⟶ F')
    (G : b ⟶ c) (x : F.ι × G.ι) (y : F'.ι × G.ι) :
    (φ ▷ G : Mat_.Hom (F ≫ G) (F' ≫ G)) x y =
      φ x.1 y.1 ▷ G.X x.2 ≫ F'.X y.1 ◁ (𝟙 G : Mat_.Hom G G) x.2 y.2 :=
  rfl

/-- The horizontal composite of two matrices of 2-morphisms `φ` from `(fᵢ)` to `(f'ᵢ')` and `ψ`
from `(gⱼ)` to `(g'ⱼ')`: its entry from the index `(i, j)` to the index `(i', j')` is the
horizontal composite in `B` of the entries `φ i i'` and `ψ j j'`. -/
theorem hcomp_apply {a b c : LocalAdditiveCompletion B} {F F' : a ⟶ b} {G G' : b ⟶ c}
    (φ : F ⟶ F') (ψ : G ⟶ G') (x : F.ι × G.ι) (y : F'.ι × G'.ι) :
    (φ ▷ G ≫ F' ◁ ψ : Mat_.Hom (F ≫ G) (F' ≫ G')) x y =
      φ x.1 y.1 ▷ G.X x.2 ≫ F'.X y.1 ◁ ψ x.2 y.2 := by
  have := whiskeringAdditive_of_additive_precomp_postcomp (B := B)
  have h : (φ ▷ G ≫ F' ◁ ψ : Mat_.Hom (F ≫ G) (F' ≫ G')) x y =
      ∑ z : F'.ι × G.ι, hcomp₂ (φ x.1 z.1) ((𝟙 G : Mat_.Hom G G) x.2 z.2) ≫
        hcomp₂ ((𝟙 F' : Mat_.Hom F' F') z.1 y.1) (ψ z.2 y.2) :=
    rfl
  rw [h]
  simp only [hcomp₂_comp_hcomp₂, Fintype.sum_prod_type, hcomp₂_sum, sum_hcomp₂, Mat_.sum_comp_id,
    Mat_.sum_id_comp]
  rfl

/-- The left unitor of the additive completion has the left unitors of `B` as its diagonal
entries. -/
theorem leftUnitor_hom_apply_self {a b : LocalAdditiveCompletion B} (F : a ⟶ b) (i : F.ι) :
    ((λ_ F).hom : Mat_.Hom (𝟙 a ≫ F) F) ((), i) i = (λ_ (F.X i)).hom := by
  change (λ_ (F.X i)).hom ≫ (𝟙 F : Mat_.Hom F F) i i = _
  rw [Mat_.id_apply_self]
  exact Category.comp_id _

/-- The right unitor of the additive completion has the right unitors of `B` as its diagonal
entries. -/
theorem rightUnitor_hom_apply_self {a b : LocalAdditiveCompletion B} (F : a ⟶ b) (i : F.ι) :
    ((ρ_ F).hom : Mat_.Hom (F ≫ 𝟙 b) F) (i, ()) i = (ρ_ (F.X i)).hom := by
  change (ρ_ (F.X i)).hom ≫ (𝟙 F : Mat_.Hom F F) i i = _
  rw [Mat_.id_apply_self]
  exact Category.comp_id _

/-- The associator of the additive completion has the associators of `B` as its entries between
corresponding triples of indices. -/
theorem associator_hom_apply_self {a b c d : LocalAdditiveCompletion B} (F : a ⟶ b) (G : b ⟶ c)
    (H : c ⟶ d) (i : F.ι) (j : G.ι) (k : H.ι) :
    ((α_ F G H).hom : Mat_.Hom ((F ≫ G) ≫ H) (F ≫ G ≫ H)) ((i, j), k) (i, j, k) =
      (α_ (F.X i) (G.X j) (H.X k)).hom := by
  change hcomp₂ (hcomp₂ ((𝟙 F : Mat_.Hom F F) i i) ((𝟙 G : Mat_.Hom G G) j j))
    ((𝟙 H : Mat_.Hom H H) k k) ≫ (α_ (F.X i) (G.X j) (H.X k)).hom = _
  rw [Mat_.id_apply_self, Mat_.id_apply_self, Mat_.id_apply_self, hcomp₂_id, hcomp₂_id]
  exact Category.id_comp _

/-- Any two parallel 1-morphisms of the additive completion have a direct sum. -/
theorem hasBinaryBiproducts_snd (a b : LocalAdditiveCompletion B) : HasBinaryBiproducts (a ⟶ b) :=
  hasBinaryBiproducts_of_finite_biproducts _

end General

section Rational

/-- In the one-object bicategory of a monoidal preadditive category, composition with a
1-morphism on the left is additive. -/
instance precomp_additive {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] (a b c : MonoidalSingleObj C) (f : a ⟶ b) : (precomp c f).Additive :=
  ⟨fun {_ _ η θ} => MonoidalPreadditive.whiskerLeft_add (X := f) (f := η) (g := θ)⟩

/-- In the one-object bicategory of a monoidal preadditive category, composition with a
1-morphism on the right is additive. -/
instance postcomp_additive {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] (a b c : MonoidalSingleObj C) (g : b ⟶ c) : (postcomp a g).Additive :=
  ⟨fun {_ _ η θ} => MonoidalPreadditive.add_whiskerRight (f := η) (g := θ) (X := g)⟩

/-- The object of the additive completion of the one-object bicategory of the vector spaces
over `ℚ`. -/
def pt : LocalAdditiveCompletion (MonoidalSingleObj (ModuleCat.{0} ℚ)) :=
  MonoidalSingleObj.star _

/-- The formal direct sum `X ⊕ Y` of two vector spaces over `ℚ`, a 1-morphism of the additive
completion of their one-object bicategory: the family indexed by the truth values with `X` at
`true` and `Y` at `false`. -/
def pair (X Y : ModuleCat.{0} ℚ) : pt ⟶ pt where
  ι := Bool
  X i := bif i then X else Y

/-- The composite of the formal sums `ℚ ⊕ ℚ²` and `ℚ² ⊕ ℚ`: its summand at the index
`(true, false)` is the tensor product of the first summand `ℚ` of the first sum and the second
summand `ℚ` of the second sum, of dimension `1`. -/
theorem finrank_comp_pair_X :
    Module.finrank ℚ (show ModuleCat.{0} ℚ from
      (pair (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ (Fin 2 → ℚ)) ≫
        pair (ModuleCat.of ℚ (Fin 2 → ℚ)) (ModuleCat.of ℚ ℚ)).X (true, false)) = 1 := by
  change Module.finrank ℚ (TensorProduct ℚ ℚ ℚ) = 1
  rw [Module.finrank_tensorProduct, Module.finrank_self, mul_one]

/-- The identity of the unit `ℚ` of the vector spaces over `ℚ` is not zero. -/
theorem id_unit_ne_zero : 𝟙 (MonoidalCategory.tensorUnit (ModuleCat.{0} ℚ)) ≠ 0 := by
  intro h
  have h1 := congrArg (fun f => f.hom (1 : ℚ)) h
  simp at h1
  exact absurd h1 (one_ne_zero (α := ℚ))

/-- The left unitor of the unit `ℚ` of the vector spaces over `ℚ` is not its own negative. -/
theorem leftUnitor_ne_neg :
    (MonoidalCategory.leftUnitor (MonoidalCategory.tensorUnit (ModuleCat.{0} ℚ))).hom ≠
      -(MonoidalCategory.leftUnitor (MonoidalCategory.tensorUnit (ModuleCat.{0} ℚ))).hom := by
  intro h
  have h1 := congrArg (fun f => f.hom ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))) h
  simp at h1
  norm_num at h1

/-- In the additive completion of the one-object bicategory of the vector spaces over `ℚ`, the
left unitor of the identity 1-morphism has the entry `λ_ ℚ`, not `-λ_ ℚ`. -/
theorem leftUnitor_hom_id_ne_neg :
    ((λ_ (𝟙 pt)).hom : Mat_.Hom (𝟙 pt ≫ 𝟙 pt) (𝟙 pt)) ((), ()) () ≠
      -(MonoidalCategory.leftUnitor (MonoidalCategory.tensorUnit (ModuleCat.{0} ℚ))).hom := by
  intro h
  exact leftUnitor_ne_neg ((leftUnitor_hom_apply_self (𝟙 pt) ()).symm.trans h)

/-- The identity 2-morphism of the identity 1-morphism of the additive completion of the
one-object bicategory of the vector spaces over `ℚ` is not zero: the identity 1-morphism is not
a zero object, as the empty formal sum is. -/
theorem id_id_ne_zero : 𝟙 (𝟙 pt) ≠ 0 := by
  intro h
  have h1 : (𝟙 (𝟙 pt) : Mat_.Hom (𝟙 pt) (𝟙 pt)) () () =
      𝟙 (MonoidalCategory.tensorUnit (ModuleCat.{0} ℚ)) :=
    Mat_.id_apply_self _ _
  have h2 : (𝟙 (𝟙 pt) : Mat_.Hom (𝟙 pt) (𝟙 pt)) () () = 0 := congrFun (congrFun h ()) ()
  exact id_unit_ne_zero (h1.symm.trans h2)

/-- The bicategory structure of the idempotent completion of the one-object bicategory of the
vector spaces over `ℚ`: the first component of the pair. -/
noncomputable abbrev idemRat :
    Bicategory (LocalIdempotentCompletion (MonoidalSingleObj (ModuleCat.{0} ℚ))) :=
  (localCompletions (MonoidalSingleObj (ModuleCat.{0} ℚ))).1

attribute [local instance 2000] idemRat

/-- The object of the idempotent completion of the one-object bicategory of the vector spaces
over `ℚ`. -/
def ptIdem : LocalIdempotentCompletion (MonoidalSingleObj (ModuleCat.{0} ℚ)) :=
  MonoidalSingleObj.star _

/-- The 1-endomorphism `(ℚ, 0)` of `ptIdem` in the first component of the pair for the
one-object bicategory of the vector spaces over `ℚ`: the unit `ℚ` with the zero idempotent. -/
def unitZero : ptIdem ⟶ ptIdem :=
  ⟨𝟙 ptIdem.as, 0, comp_zero⟩

/-- In the idempotent completion of the one-object bicategory of the vector spaces over `ℚ`,
the 1-morphism `(ℚ, 0)` has a single 2-endomorphism: a 2-endomorphism `φ` of it is
`0 ≫ φ ≫ 0`. -/
theorem subsingleton_end_unitZero : Subsingleton (unitZero ⟶ unitZero) :=
  ⟨fun φ ψ => Karoubi.Hom.ext
    (φ.comm.symm.trans (zero_comp.trans (zero_comp.symm.trans ψ.comm)))⟩

/-- In the idempotent completion of the one-object bicategory of the vector spaces over `ℚ`,
the identity 1-morphism `(ℚ, 𝟙)` has two different 2-endomorphisms, the identity and zero. -/
theorem not_subsingleton_end_id : ¬ Subsingleton (𝟙 ptIdem ⟶ 𝟙 ptIdem) := by
  intro h
  have h1 := h.elim (𝟙 (𝟙 ptIdem)) ⟨0, (Category.id_comp _).trans zero_comp⟩
  exact id_unit_ne_zero (congrArg Karoubi.Hom.f h1)

/-- In the idempotent completion of the one-object bicategory of the vector spaces over `ℚ`,
the 1-morphism `(ℚ, 0)` is not isomorphic to the identity 1-morphism `(ℚ, 𝟙)`. -/
theorem not_nonempty_unitZero_iso_id : ¬ Nonempty (unitZero ≅ 𝟙 ptIdem) := by
  rintro ⟨e⟩
  have h1 : e.inv.f ≫ e.hom.f = 𝟙 _ := congrArg Karoubi.Hom.f e.inv_hom_id
  have h2 : e.hom.f = 0 := (Karoubi.p_comp e.hom).symm.trans zero_comp
  rw [h2, comp_zero] at h1
  exact id_unit_ne_zero h1.symm

/-- In the idempotent completion of the one-object bicategory of the vector spaces over `ℚ`,
the 1-morphism `(ℚ, 0)` is a retract of the identity 1-morphism `(ℚ, 𝟙)`, and the composite
through it is the idempotent `0` of `ℚ`: it splits that idempotent. -/
theorem exists_splitting_unitZero :
    ∃ (i : unitZero ⟶ 𝟙 ptIdem) (r : 𝟙 ptIdem ⟶ unitZero),
      i ≫ r = 𝟙 unitZero ∧ (r ≫ i).f = 0 :=
  ⟨⟨0, zero_comp⟩, ⟨0, (Category.id_comp _).trans zero_comp⟩, Karoubi.Hom.ext zero_comp,
    zero_comp⟩

end Rational

section TwoObjects

open VecZ4Linear

/-- The two objects of the two-object `Vec_{ℤ/4}` over `𝔽₅`. -/
inductive TwoZ4 : Type where
  /-- The first object. -/
  | fst : TwoZ4
  /-- The second object. -/
  | snd : TwoZ4

/-- The two-object `Vec_{ℤ/4}` over `𝔽₅`: the 1-morphisms between any two objects are the
elements of `ℤ/4`, composed by addition; a 2-morphism from `f` to `g` is a scalar of `𝔽₅`, zero
unless `f = g`; the 2-morphisms are composed by multiplication, and whiskering is the identity
on scalars. -/
instance : Bicategory TwoZ4 where
  Hom _ _ := Cell1
  id _ := (0 : Cell1)
  comp f g := (f + g : Cell1)
  whiskerLeft f _ _ η := whiskerL f η
  whiskerRight η h := whiskerR η h
  associator f g h := oneIso (add_assoc f g h)
  leftUnitor f := oneIso (zero_add f)
  rightUnitor f := oneIso (add_zero f)
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft η := Cell2.ext (eq_one_mul_mul_one' (Cell2.val η))
  comp_whiskerLeft _ _ _ _ η := Cell2.ext (eq_one_mul_mul_one' (Cell2.val η))
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id η := Cell2.ext (eq_one_mul_mul_one' (Cell2.val η))
  whiskerRight_comp η _ _ := Cell2.ext (eq_one_mul_mul_one' (Cell2.val η))
  whisker_assoc _ _ _ η _ := Cell2.ext (eq_one_mul_mul_one' (Cell2.val η))
  whisker_exchange η θ := Cell2.ext (mul_comm (Cell2.val θ) (Cell2.val η))
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

/-- The 2-morphisms of the two-object `Vec_{ℤ/4}` between two 1-morphisms are added as scalars
of `𝔽₅`. -/
instance (p q : TwoZ4) : Preadditive (p ⟶ q) where
  homGroup f g := (inferInstance : AddCommGroup (Cell2 f g))
  add_comp _ _ _ _ _ _ := Cell2.ext (add_mul _ _ _)
  comp_add _ _ _ _ _ _ := Cell2.ext (mul_add _ _ _)

/-- In the two-object `Vec_{ℤ/4}` whiskering on the left is the identity on scalars, so it is
additive. -/
instance (p q r : TwoZ4) (f : p ⟶ q) : (precomp r f).Additive :=
  ⟨rfl⟩

/-- In the two-object `Vec_{ℤ/4}` whiskering on the right is the identity on scalars, so it is
additive. -/
instance (p q r : TwoZ4) (g : q ⟶ r) : (postcomp p g).Additive :=
  ⟨rfl⟩

/-- The first object of the additive completion of the two-object `Vec_{ℤ/4}`. -/
def fstZ4 : LocalAdditiveCompletion TwoZ4 :=
  TwoZ4.fst

/-- The second object of the additive completion of the two-object `Vec_{ℤ/4}`. -/
def sndZ4 : LocalAdditiveCompletion TwoZ4 :=
  TwoZ4.snd

/-- The formal direct sum `f ⊕ g` of two elements of `ℤ/4`, a 1-morphism from `p` to `q` of the
additive completion of the two-object `Vec_{ℤ/4}`: the family indexed by the truth values with
`f` at `true` and `g` at `false`. -/
def sumZ4 (p q : LocalAdditiveCompletion TwoZ4) (f g : ZMod 4) : p ⟶ q where
  ι := Bool
  X i := bif i then (f : Cell1) else g

/-- The one-member family of an element `g` of `ℤ/4`, a 1-morphism from `p` to `q` of the
additive completion of the two-object `Vec_{ℤ/4}`. -/
def singleZ4 (p q : LocalAdditiveCompletion TwoZ4) (g : ZMod 4) : p ⟶ q where
  ι := Unit
  X _ := (g : Cell1)

/-- In the additive completion of the two-object `Vec_{ℤ/4}`, the composite of the formal sums
`1 ⊕ 2` from the first object to the second and `3 ⊕ 1` from the second back to the first has
the summand `2 + 1 = 3` at the index `(false, false)`, and the summand `1 + 1 = 2`, not
`2 + 3 = 1`, at the index `(true, false)`. -/
theorem comp_sumZ4_X :
    (show ZMod 4 from (sumZ4 fstZ4 sndZ4 1 2 ≫ sumZ4 sndZ4 fstZ4 3 1).X
      (false, false)) = 3 ∧
    (show ZMod 4 from (sumZ4 fstZ4 sndZ4 1 2 ≫ sumZ4 sndZ4 fstZ4 3 1).X
      (true, false)) = 2 :=
  ⟨rfl, rfl⟩

/-- In the additive completion of the two-object `Vec_{ℤ/4}` whiskering is the identity on
scalars: the entry of `F ◁ ψ` from `(i, j)` to `(i, j')` is the scalar `ψ j j'`. -/
theorem val_whiskerLeft_apply {p q r : LocalAdditiveCompletion TwoZ4} (F : p ⟶ q)
    {G G' : q ⟶ r} (ψ : G ⟶ G') (i : F.ι) (j : G.ι) (j' : G'.ι) :
    Cell2.val ((F ◁ ψ : Mat_.Hom (F ≫ G) (F ≫ G')) (i, j) (i, j')) = Cell2.val (ψ j j') := by
  change Cell2.val ((𝟙 F : Mat_.Hom F F) i i) * Cell2.val (ψ j j') = _
  rw [Mat_.id_apply_self]
  exact one_mul _

/-- In the additive completion of the two-object `Vec_{ℤ/4}` the 2-endomorphisms of the
one-member family of an element `g` of `ℤ/4` between the two objects are the scalars of `𝔽₅`. -/
theorem bijective_val_end_singleZ4 (g : ZMod 4) :
    Function.Bijective
      fun φ : singleZ4 fstZ4 sndZ4 g ⟶ singleZ4 fstZ4 sndZ4 g =>
        Cell2.val (φ () ()) :=
  ⟨fun _ _ h => funext fun _ => funext fun _ => Cell2.ext h,
    fun c => ⟨fun _ _ => ⟨c, fun h => absurd rfl h⟩, rfl⟩⟩

end TwoObjects

end LocalCompletionsSanity

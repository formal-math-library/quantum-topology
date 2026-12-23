import Canon.Lemmas.Bicategory.GradedWords.CopiesPresemisimple
import Canon.Lemmas.Bicategory.GradedWords.CopiesSemistrict
import Mathlib.Data.Complex.Basic

/-!
# Copies of the 2-category of words with semilinear tensor products

Let `φ : Q →* R` be a homomorphism of monoids and let `R` act on the field `k` by automorphisms.
The 2-category of copies of the 2-category of words along `φ` has a semistrict monoidal structure
in which `A ⊗ -` applies the automorphism of the label of `A` to the entries of the matrices, while
`- ⊗ A` keeps them. It is additive in the 2-morphisms, and `A ⊗ -` is semilinear.

For the complex numbers with the action of the group of order two by conjugation this is a
2-category with all properties of a prefusion 2-category but one: the tensor products `A ⊗ -` are
not linear.

## Main definitions

* `GradedWords.mapEntries s`: the matrix with the homomorphism `s` applied to its entries.
* `GradedWords.Copies.semilinear φ s b`: the semistrict monoidal structure.
* `GradedWords.Copies.conjugate`: the structure over the complex numbers, with conjugation.

## Main results

* `GradedWords.Copies.semilinear_tensorLeft_map_smul`: `A ⊗ -` is semilinear.
* `GradedWords.Copies.exists_conjugate_tensorLeft_map_smul_ne`: it is not linear for conjugation.
-/

universe u v w w'

open CategoryTheory Bicategory Limits MonoidalCategory

namespace GradedWords

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k]

section MapEntries

variable (s : k →+* k) {l l' l'' : Word G k}

/-- The matrix with the homomorphism `s` applied to its entries. -/
def mapEntries (S : l ⟶ l') : l ⟶ l' where
  toFun x y := s (S.toFun x y)
  supp x y h := S.supp x y fun h0 => h (by rw [h0, map_zero])

/-- The entries of the new matrix. -/
theorem mapEntries_toFun (S : l ⟶ l') (x y : List (G × ℕ)) :
    (mapEntries s S).toFun x y = s (S.toFun x y) :=
  rfl

/-- The identity matrix stays as it is. -/
theorem mapEntries_id (l : Word G k) : mapEntries s (𝟙 l) = 𝟙 l :=
  hom_ext <| by
    funext x y
    rw [mapEntries_toFun, id_toFun, apply_ite s, map_one, map_zero]

/-- The products of matrices are kept. -/
theorem mapEntries_comp (S : l ⟶ l') (T : l' ⟶ l'') :
    mapEntries s (S ≫ T) = mapEntries s S ≫ mapEntries s T :=
  hom_ext <| by
    funext x y
    simp only [mapEntries_toFun, comp_toFun, map_sum, map_mul]

/-- The sums of matrices are kept. -/
theorem mapEntries_add (S T : l ⟶ l') :
    mapEntries s (S + T) = mapEntries s S + mapEntries s T :=
  hom_ext <| by
    funext x y
    exact map_add s _ _

/-- A multiple of a matrix goes to the multiple by the image of the scalar. -/
theorem mapEntries_smul (r : k) (S : l ⟶ l') : mapEntries s (r • S) = s r • mapEntries s S :=
  hom_ext <| by
    funext x y
    exact map_mul s _ _

/-- The Kronecker products are kept. -/
theorem mapEntries_tensorHom {m m' : Word G k} (S : l ⟶ l') (T : m ⟶ m') :
    mapEntries s (tensorHom S T) = tensorHom (mapEntries s S) (mapEntries s T) :=
  hom_ext <| by
    funext x y
    exact map_mul s _ _

/-- The braiding for a bicharacter with fixed values stays as it is. -/
theorem mapEntries_swap (b : Bichar G k) (hb : ∀ g h, s (b g h) = b g h) (l l' : Word G k) :
    mapEntries s (swap b l l') = swap b l l' :=
  hom_ext <| by
    funext x y
    rw [mapEntries_toFun, swap, apply_ite s, hb, map_zero]

end MapEntries

namespace Copies

variable {Q : Type w} {R : Type w'}

section Twist

variable {φ : Q → R} {x y x' y' : Copies G k φ}

/-- A 1-morphism from `x` to `y`, read as one from `x'` to `y'`, with the homomorphism `s` applied to
the entries of the matrices. -/
abbrev twist (s : k →+* k) (h : φ x.as = φ y.as → φ x'.as = φ y'.as) : (x ⟶ y) ⥤ (x' ⟶ y') where
  obj V := ⟨V.obj, fun hn => V.isZero fun h' => hn (h h')⟩
  map f := mapEntries s f
  map_id V := mapEntries_id s V.obj
  map_comp f g := mapEntries_comp s f g

/-- Twists by equal homomorphisms between equal objects are equal. -/
theorem twist_heq {x'' y'' : Copies G k φ} {s s' : k →+* k} (hs : s = s')
    (h : φ x.as = φ y.as → φ x'.as = φ y'.as) (h' : φ x.as = φ y.as → φ x''.as = φ y''.as)
    (hx : x' = x'') (hy : y' = y'') : HEq (twist (G := G) s h) (twist (G := G) s' h') := by
  subst hs hx hy
  rfl

/-- The twist by the identity of the field between equal objects is the identity. -/
theorem twist_heq_id {s : k →+* k} (hs : s = RingHom.id k)
    (h : φ x.as = φ y.as → φ x'.as = φ y'.as) (hx : x' = x) (hy : y' = y) :
    HEq (twist (G := G) s h) (𝟭 (x ⟶ y)) := by
  subst hs hx hy
  rfl

end Twist

variable [Monoid Q] [MulOneClass R] (φ : Q →* R) (s : R →* RingAut k) (b : Bichar G k)
  (hb : ∀ r g h, s r (b g h) = b g h)

/-- The semistrict monoidal structure on the copies of the 2-category of words in which `A ⊗ -`
applies the automorphism `s` of the label of `A` to the entries of the matrices, for a bicharacter
with values that these automorphisms fix. -/
def semilinear : SemistrictMonoidal (Copies G k φ) where
  tensorObj x y := ⟨x.as * y.as⟩
  tensorUnit := ⟨1⟩
  tensorLeft A {_ _} := twist (s (φ A.as) : k →+* k) (map_mul_left_eq φ A.as)
  tensorRight A {_ _} := relabel (map_mul_right_eq φ A.as)
  tensorLeft_id _ _ := rfl
  tensorLeft_comp := by
    intros
    rfl
  tensorLeft_whiskerLeft A _ _ _ f _ _ β := by
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    refine (mapEntries_tensorHom _ (𝟙 f.obj) β).trans ?_
    rw [mapEntries_id]
    rfl
  tensorLeft_whiskerRight A _ _ _ _ _ α g := by
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    refine (mapEntries_tensorHom _ α (𝟙 g.obj)).trans ?_
    rw [mapEntries_id]
    rfl
  tensorRight_id _ _ := rfl
  tensorRight_comp := by
    intros
    rfl
  tensorRight_whiskerLeft := by
    intros
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  tensorRight_whiskerRight := by
    intros
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  tensorObj_unit_left A := Copies.ext (one_mul A.as)
  tensorObj_unit_right A := Copies.ext (mul_one A.as)
  tensorObj_assoc A X Y := Copies.ext (mul_assoc A.as X.as Y.as)
  tensorLeft_unit X Y :=
    twist_heq_id (by rw [map_one, map_one]; rfl) (map_mul_left_eq φ 1) (Copies.ext (one_mul X.as))
      (Copies.ext (one_mul Y.as))
  tensorRight_unit X Y :=
    relabel_heq_id (map_mul_right_eq φ 1) (Copies.ext (mul_one X.as)) (Copies.ext (mul_one Y.as))
  tensorLeft_tensorLeft A A' X Y :=
    twist_heq (s := (s (φ A.as) : k →+* k).comp (s (φ A'.as) : k →+* k))
      (by rw [map_mul, map_mul]; rfl)
      (fun h => map_mul_left_eq φ A.as (map_mul_left_eq φ A'.as h))
      (map_mul_left_eq φ (A.as * A'.as)) (Copies.ext (mul_assoc A.as A'.as X.as).symm)
      (Copies.ext (mul_assoc A.as A'.as Y.as).symm)
  tensorRight_tensorRight A A' X Y :=
    relabel_heq (fun h => map_mul_right_eq φ A'.as (map_mul_right_eq φ A.as h))
      (map_mul_right_eq φ (A.as * A'.as)) (Copies.ext (mul_assoc X.as A.as A'.as))
      (Copies.ext (mul_assoc Y.as A.as A'.as))
  tensorLeft_tensorRight A A' X Y :=
    twist_heq rfl (fun h => map_mul_left_eq φ A.as (map_mul_right_eq φ A'.as h))
      (fun h => map_mul_right_eq φ A'.as (map_mul_left_eq φ A.as h))
      (Copies.ext (mul_assoc A.as X.as A'.as).symm) (Copies.ext (mul_assoc A.as Y.as A'.as).symm)
  interchange f g := isoMk (swapIso b g.obj f.obj)
  interchange_id_left := (semistrict φ b).interchange_id_left
  interchange_id_right := (semistrict φ b).interchange_id_right
  interchange_comp_left := (semistrict φ b).interchange_comp_left
  interchange_comp_right := (semistrict φ b).interchange_comp_right
  interchange_naturality_left := (semistrict φ b).interchange_naturality_left
  interchange_naturality_right {A A' _ _} f g g' β := by
    by_cases h : φ A.as = φ A'.as
    · have h1 := swap_naturality_left b (mapEntries (s (φ A.as) : k →+* k) β) f.obj
      refine h1.trans ?_
      rw [h]
      rfl
    · exact (isZero_append_right g.obj (f.isZero h)).eq_of_src _ _
  interchange_tensorLeft A {X X' Y Y'} g h :=
    hom₂_heq _ _ (Copies.ext (mul_assoc A.as X.as Y.as)) (Copies.ext (mul_assoc A.as X'.as Y'.as))
      rfl rfl (congrArg Hom.toFun (mapEntries_swap _ b (hb (φ A.as)) h.obj g.obj).symm)
  interchange_tensorRight_tensorLeft X {A A' Y Y'} f h :=
    hom₂_heq _ _ (Copies.ext (mul_assoc A.as X.as Y.as)) (Copies.ext (mul_assoc A'.as X.as Y'.as))
      rfl rfl rfl
  interchange_tensorRight C {A A' X X'} f g :=
    hom₂_heq _ _ (Copies.ext (mul_assoc A.as X.as C.as).symm)
      (Copies.ext (mul_assoc A'.as X'.as C.as).symm) rfl rfl rfl

/-- `A ⊗ -` is additive in the 2-morphisms. -/
theorem semilinear_tensorLeft_map_add (A : Copies G k φ) {X Y : Copies G k φ} {f g : X ⟶ Y}
    (α β : f ⟶ g) :
    ((semilinear φ s b hb).tensorLeft A).map (α + β) =
      ((semilinear φ s b hb).tensorLeft A).map α + ((semilinear φ s b hb).tensorLeft A).map β :=
  mapEntries_add _ α β

/-- `A ⊗ -` **is semilinear** in the 2-morphisms, for the automorphism of the label of `A`. -/
theorem semilinear_tensorLeft_map_smul (A : Copies G k φ) {X Y : Copies G k φ} {f g : X ⟶ Y}
    (r : k) (α : f ⟶ g) :
    ((semilinear φ s b hb).tensorLeft A).map (r • α) =
      s (φ A.as) r • ((semilinear φ s b hb).tensorLeft A).map α :=
  mapEntries_smul _ r α

/-- Objects with inverse labels are dual: the counit and the unit are empty words. -/
theorem semilinear_exists_dual {A A' : Copies G k φ} (h : A.as * A'.as = 1) (h' : A'.as * A.as = 1) :
    ∃ (e : (semilinear φ s b hb).tensorObj A A' ⟶ (semilinear φ s b hb).tensorUnit)
      (i : (semilinear φ s b hb).tensorUnit ⟶ (semilinear φ s b hb).tensorObj A' A),
      Nonempty (eqToHom ((semilinear φ s b hb).tensorObj_unit_right A).symm ≫
          ((semilinear φ s b hb).tensorLeft A).obj i ≫
          eqToHom ((semilinear φ s b hb).tensorObj_assoc A A' A).symm ≫
          ((semilinear φ s b hb).tensorRight A).obj e ≫
          eqToHom ((semilinear φ s b hb).tensorObj_unit_left A) ≅ 𝟙 A) ∧
        Nonempty (𝟙 A' ≅ eqToHom ((semilinear φ s b hb).tensorObj_unit_left A').symm ≫
          ((semilinear φ s b hb).tensorRight A').obj i ≫
          eqToHom ((semilinear φ s b hb).tensorObj_assoc A' A A') ≫
          ((semilinear φ s b hb).tensorLeft A').obj e ≫
          eqToHom ((semilinear φ s b hb).tensorObj_unit_right A')) := by
  refine ⟨ofEq (congrArg φ h) Word.nil, ofEq (congrArg φ h'.symm) Word.nil,
    ⟨eqToIso (Hom₁.ext ?_)⟩, ⟨eqToIso (Hom₁.ext ?_)⟩⟩
  · simp only [comp_obj, eqToHom_obj]
    rfl
  · simp only [comp_obj, eqToHom_obj]
    rfl

/-! ### Conjugation -/

/-- The group of order two acts on the complex numbers by conjugation. -/
def conjugation : ℤˣ →* RingAut ℂ where
  toFun u := if u = 1 then 1 else starRingAut
  map_one' := if_pos rfl
  map_mul' u v := by
    have h : (starRingAut : RingAut ℂ) * starRingAut = 1 := RingEquiv.ext star_star
    obtain rfl | rfl := Int.units_eq_one_or u <;> obtain rfl | rfl := Int.units_eq_one_or v <;>
      simp [h]

/-- Two copies of the 2-category of words over the complex numbers, where `A ⊗ -` conjugates the
entries of the matrices for the one that is not the unit. -/
noncomputable def conjugate : SemistrictMonoidal (Copies PUnit.{1} ℂ (MonoidHom.id ℤˣ)) :=
  semilinear (MonoidHom.id ℤˣ) conjugation (Bichar.trivial PUnit.{1} ℂ) fun r _ _ =>
    map_one (conjugation r)

/-- **Tensor products with an object need not be linear**: here it conjugates the scalars. -/
theorem exists_conjugate_tensorLeft_map_smul_ne :
    ∃ (A X : Copies PUnit.{1} ℂ (MonoidHom.id ℤˣ)) (r : ℂ),
      (conjugate.tensorLeft A).map (r • 𝟙 (𝟙 X)) ≠ r • (conjugate.tensorLeft A).map (𝟙 (𝟙 X)) := by
  refine ⟨⟨-1⟩, ⟨1⟩, Complex.I, fun h => ?_⟩
  have h1 : conjugation (-1) (Complex.I * Hom.toFun (𝟙 (Word.nil : Word PUnit.{1} ℂ)) [] []) =
      Complex.I * conjugation (-1) (Hom.toFun (𝟙 (Word.nil : Word PUnit.{1} ℂ)) [] []) :=
    congrArg (fun α => Hom.toFun α [] []) h
  have h2 : conjugation (-1) Complex.I = -Complex.I := by simp [conjugation]
  rw [id_toFun, if_pos ⟨rfl, mem_Ix_nil.2 rfl⟩, mul_one, map_one, mul_one, h2] at h1
  exact Complex.I_ne_zero (self_eq_neg.1 h1.symm)

end Copies

end GradedWords

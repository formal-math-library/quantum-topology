import Canon.CategoryTheory.Enriched.DGSymmetricMonoidal
import Canon.Lemmas.CategoryTheory.Enriched.DualNumberTensor
import Canon.Lemmas.CategoryTheory.Enriched.GradedLineDG
import Canon.Lemmas.CategoryTheory.Enriched.OfChainDGCategory

/-!
# Tests for differential graded symmetric monoidal categories

General consequences of the axioms; the category `Z⁰` of closed morphisms of degree `0`, on which
the structure satisfies Mac Lane's axioms for a symmetric monoidal category less its unit; the
graded lines `k[n]` with the Koszul signs, where the sign of the symmetry is forced, a unit
exists for the lines of all degrees and none for those of positive degrees, and the structures
without the Koszul sign in the symmetry or in the tensor product are refused; the dual numbers
`k[ε]` with `d ε = c`, a graded commutative algebra whose differential is not zero; and the link
with the graded form `DGSymmetricMonoidalCategory` of the notion.
-/

namespace CategoryTheory

namespace EnrichedDGCategory

namespace SymmetricMonoidalSanity

universe w v u

open SymmetricMonoidal

section General

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C]
  [SymmetricMonoidal k C]

/-- The tensor product of closed morphisms is closed. -/
theorem d_tensorHom_eq_zero {X X' Y Y' : C} (p q n : ℤ) (h : p + q = n)
    (f : (hom (k := k) X X').X p) (g : (hom (k := k) Y Y').X q)
    (hf : ((hom (k := k) X X').d p (p - 1)).hom f = 0)
    (hg : ((hom (k := k) Y Y').d q (q - 1)).hom g = 0) :
    ((hom (k := k) (tensorObj (k := k) X Y) (tensorObj (k := k) X' Y')).d n (n - 1)).hom
      (tensorHom p q n h f g) = 0 := by
  rw [d_tensorHom, hf, hg, map_zero, LinearMap.zero_apply, map_zero, smul_zero, add_zero]

/-- On morphisms of degree `0` the interchange law has no sign:
`(f ⊗ g) ∘ (f' ⊗ g') = (f ∘ f') ⊗ (g ∘ g')`. -/
theorem tensorHom_comp_zero {X X' X'' Y Y' Y'' : C} (f : (hom (k := k) X' X'').X 0)
    (g : (hom (k := k) Y' Y'').X 0) (f' : (hom (k := k) X X').X 0)
    (g' : (hom (k := k) Y Y').X 0) :
    comp 0 0 0 rfl (tensorHom 0 0 0 rfl f g) (tensorHom 0 0 0 rfl f' g') =
      tensorHom (k := k) 0 0 0 rfl (comp 0 0 0 rfl f f') (comp 0 0 0 rfl g g') := by
  have h := tensorHom_comp (k := k) 0 0 0 0 0 0 0 0 0 rfl rfl rfl rfl rfl rfl f g f' g'
  rwa [mul_zero, Int.negOnePow_zero, one_smul] at h

/-- On morphisms of degree `0` the symmetry isomorphisms are natural with no sign:
`s ∘ (f ⊗ g) = (g ⊗ f) ∘ s`. -/
theorem braiding_naturality_zero {X X' Y Y' : C} (f : (hom (k := k) X X').X 0)
    (g : (hom (k := k) Y Y').X 0) :
    comp 0 0 0 rfl (braiding X' Y') (tensorHom 0 0 0 rfl f g) =
      comp 0 0 0 rfl (tensorHom 0 0 0 rfl g f) (braiding (k := k) X Y) := by
  have h := braiding_naturality (k := k) 0 0 0 rfl rfl f g
  rwa [mul_zero, Int.negOnePow_zero, one_smul] at h

/-- The inverse of the associativity isomorphism is closed. -/
theorem d_associatorInv (X Y Z : C) :
    ((hom (k := k) (tensorObj (k := k) X (tensorObj (k := k) Y Z))
      (tensorObj (k := k) (tensorObj (k := k) X Y) Z)).d 0 (-1)).hom (associatorInv X Y Z) = 0 := by
  have h₁ := leibniz (k := k) 0 0 0 (-1) (-1) (-1) rfl (by norm_num) (by norm_num) (by norm_num)
    (associatorInv (k := k) X Y Z) (associator (k := k) X Y Z)
  rw [associatorInv_comp_associator, d_id, d_associator, map_zero, smul_zero, add_zero] at h₁
  have h₂ := assoc (k := k) (-1) 0 0 (-1) 0 (-1) (by norm_num) (by norm_num) rfl (by norm_num)
    (((hom (k := k) (tensorObj (k := k) X (tensorObj (k := k) Y Z))
      (tensorObj (k := k) (tensorObj (k := k) X Y) Z)).d 0 (-1)).hom (associatorInv X Y Z))
    (associator (k := k) X Y Z) (associatorInv (k := k) X Y Z)
  rw [← h₁, associator_comp_associatorInv, comp_id, map_zero, LinearMap.zero_apply] at h₂
  exact h₂.symm

/-- The inverse of the associativity isomorphism is determined by it: a left inverse of the
associativity isomorphism is its inverse. -/
theorem eq_associatorInv_of_comp_eq_id (X Y Z : C)
    (b : (hom (k := k) (tensorObj (k := k) X (tensorObj (k := k) Y Z))
      (tensorObj (k := k) (tensorObj (k := k) X Y) Z)).X 0)
    (hb : comp 0 0 0 rfl b (associator X Y Z) = id (k := k) _) : b = associatorInv X Y Z := by
  have h := assoc (k := k) 0 0 0 0 0 0 rfl rfl rfl rfl b (associator (k := k) X Y Z)
    (associatorInv (k := k) X Y Z)
  rw [hb, associator_comp_associatorInv, id_comp, comp_id] at h
  exact h.symm

end General

section ZeroCycles

variable (k : Type w) [CommRing k] (C : Type u) [EnrichedDGCategory.{v} k C]
  [SymmetricMonoidal k C]

/-- The tensor product of two objects of the category `Z⁰` of closed morphisms of degree `0`. -/
def underlyingTensorObj (X Y : ZeroCycles k C) : ZeroCycles k C :=
  (EnrichedDGCategory.ZeroCycles.mk (tensorObj (k := k) X.as Y.as))

variable {k C}

/-- The tensor product of two closed morphisms of degree `0`, a morphism of `Z⁰`. -/
def underlyingTensorHom {X X' Y Y' : ZeroCycles k C} (f : X ⟶ X') (g : Y ⟶ Y') :
    underlyingTensorObj k C X Y ⟶ underlyingTensorObj k C X' Y' :=
  ⟨tensorHom 0 0 0 rfl (Subtype.val f) (Subtype.val g), LinearMap.mem_ker.2
    (d_tensorHom_eq_zero 0 0 0 rfl _ _ (LinearMap.mem_ker.1 f.2) (LinearMap.mem_ker.1 g.2))⟩

/-- In `Z⁰` the tensor product preserves identities. -/
theorem underlyingTensorHom_id (X Y : ZeroCycles k C) :
    underlyingTensorHom (𝟙 X) (𝟙 Y) = 𝟙 (underlyingTensorObj k C X Y) :=
  Subtype.ext (tensorHom_id X.as Y.as)

/-- In `Z⁰` the tensor product preserves composition: it is a functor of two variables. -/
theorem underlyingTensorHom_comp {X X' X'' Y Y' Y'' : ZeroCycles k C} (f : X ⟶ X')
    (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    underlyingTensorHom (f ≫ f') (g ≫ g') = underlyingTensorHom f g ≫ underlyingTensorHom f' g' :=
  Subtype.ext (tensorHom_comp_zero _ _ _ _).symm

/-- The associativity isomorphism of `Z⁰`. -/
def underlyingAssociator (X Y Z : ZeroCycles k C) :
    underlyingTensorObj k C (underlyingTensorObj k C X Y) Z ≅
      underlyingTensorObj k C X (underlyingTensorObj k C Y Z) where
  hom := ⟨associator X.as Y.as Z.as, LinearMap.mem_ker.2 (d_associator _ _ _ _)⟩
  inv := ⟨associatorInv X.as Y.as Z.as, LinearMap.mem_ker.2 (d_associatorInv _ _ _)⟩
  hom_inv_id := Subtype.ext (associatorInv_comp_associator _ _ _)
  inv_hom_id := Subtype.ext (associator_comp_associatorInv _ _ _)

/-- The symmetry isomorphism of `Z⁰`, its own inverse. -/
def underlyingBraiding (X Y : ZeroCycles k C) :
    underlyingTensorObj k C X Y ≅ underlyingTensorObj k C Y X where
  hom := ⟨braiding X.as Y.as, LinearMap.mem_ker.2 (d_braiding _ _ _)⟩
  inv := ⟨braiding Y.as X.as, LinearMap.mem_ker.2 (d_braiding _ _ _)⟩
  hom_inv_id := Subtype.ext (braiding_comp_braiding _ _)
  inv_hom_id := Subtype.ext (braiding_comp_braiding _ _)

/-- Mac Lane's naturality of the associativity isomorphisms, in `Z⁰`. -/
theorem underlyingAssociator_naturality {X X' Y Y' Z Z' : ZeroCycles k C} (f : X ⟶ X')
    (g : Y ⟶ Y') (e : Z ⟶ Z') :
    underlyingTensorHom (underlyingTensorHom f g) e ≫ (underlyingAssociator X' Y' Z').hom =
      (underlyingAssociator X Y Z).hom ≫ underlyingTensorHom f (underlyingTensorHom g e) :=
  Subtype.ext (associator_naturality (k := k) 0 0 0 0 0 0 rfl rfl rfl rfl _ _ _)

/-- Mac Lane's naturality of the symmetry isomorphisms, in `Z⁰`: no sign. -/
theorem underlyingBraiding_naturality {X X' Y Y' : ZeroCycles k C} (f : X ⟶ X') (g : Y ⟶ Y') :
    underlyingTensorHom f g ≫ (underlyingBraiding X' Y').hom =
      (underlyingBraiding X Y).hom ≫ underlyingTensorHom g f :=
  Subtype.ext (braiding_naturality_zero _ _)

/-- Mac Lane's symmetry axiom, in `Z⁰`. -/
theorem underlyingBraiding_symmetry (X Y : ZeroCycles k C) :
    (underlyingBraiding X Y).hom ≫ (underlyingBraiding Y X).hom =
      𝟙 (underlyingTensorObj k C X Y) :=
  (underlyingBraiding X Y).hom_inv_id

/-- Mac Lane's pentagon axiom, in `Z⁰`. -/
theorem underlying_pentagon (W X Y Z : ZeroCycles k C) :
    underlyingTensorHom (underlyingAssociator W X Y).hom (𝟙 Z) ≫
        (underlyingAssociator W (underlyingTensorObj k C X Y) Z).hom ≫
          underlyingTensorHom (𝟙 W) (underlyingAssociator X Y Z).hom =
      (underlyingAssociator (underlyingTensorObj k C W X) Y Z).hom ≫
        (underlyingAssociator W X (underlyingTensorObj k C Y Z)).hom :=
  by
  rw [← Category.assoc]
  exact Subtype.ext (pentagon W.as X.as Y.as Z.as).symm

/-- Mac Lane's hexagon axiom, in `Z⁰`. -/
theorem underlying_hexagon (X Y Z : ZeroCycles k C) :
    (underlyingAssociator X Y Z).hom ≫
        (underlyingBraiding X (underlyingTensorObj k C Y Z)).hom ≫
          (underlyingAssociator Y Z X).hom =
      underlyingTensorHom (underlyingBraiding X Y).hom (𝟙 Z) ≫
        (underlyingAssociator Y X Z).hom ≫ underlyingTensorHom (𝟙 Y) (underlyingBraiding X Z).hom :=
  by
  rw [← Category.assoc, ← Category.assoc]
  exact Subtype.ext (hexagon X.as Y.as Z.as)

end ZeroCycles

section GradedLine

variable (k : Type u) [CommRing k] {M : Type u} [AddCommSemigroup M] (deg : AddHom M ℤ)

/-- The example of the source: the graded lines `k[deg a]`, with `k[m] ⊗ k[n] = k[m + n]`, the
tensor product of morphisms `f ⊗ g = (-1) ^ (|g| deg a) f g` for `f` with source `a`, the
associativity isomorphisms `1` and the symmetry isomorphisms `(-1) ^ (deg a deg b)`. -/
@[reducible]
noncomputable def gradedLineSymmetricMonoidal : SymmetricMonoidal k (GradedLineObj deg) where
  tensorObj (a b : M) := a + b
  tensorHom _ _ _ h := gradedLineTensorHom h
  d_tensorHom _ _ _ _ f g := gradedLineTensorHom_zero (by omega) (by omega) f g
  tensorHom_id (a b : M) := gradedLineTensorHom_id a b
  tensorHom_comp _ _ _ _ _ _ _ _ _ hm hm' h₁ h₂ h h' f g f' g' :=
    gradedLineTensorHom_comp hm hm' h₁ h₂ h h' f g f' g'
  associator (a b c : M) := gradedLineAssociator a b c
  associatorInv (a b c : M) := gradedLineAssociatorInv a b c
  d_associator _ _ _ _ := rfl
  associatorInv_comp_associator (a b c : M) := gradedLineAssociatorInv_comp_associator a b c
  associator_comp_associatorInv (a b c : M) := gradedLineAssociator_comp_associatorInv a b c
  associator_naturality _ _ _ _ _ _ hm hm' h h' f g e :=
    gradedLineAssociator_naturality hm hm' h h' f g e
  braiding (a b : M) := gradedLineBraiding a b
  d_braiding _ _ _ := rfl
  braiding_comp_braiding (a b : M) := gradedLineBraiding_comp_braiding a b
  braiding_naturality _ _ _ h h' f g := gradedLineBraiding_naturality h h' f g
  pentagon (a b c e : M) := gradedLine_pentagon a b c e
  hexagon (a b c : M) := gradedLine_hexagon a b c

/-- The graded lines carry a differential graded symmetric monoidal structure with
`k[m] ⊗ k[n] = k[m + n]`, with `f ⊗ g = (-1) ^ (|g| deg a) f g`, with the symmetry
`(-1) ^ (deg a deg b)` and with the associativity isomorphisms `1`. -/
theorem exists_symmetricMonoidal_gradedLine :
    ∃ S : SymmetricMonoidal k (GradedLineObj deg),
      (∀ a b : M, S.tensorObj a b = a + b) ∧
      (∀ (a a' b b' : M) (p q n : ℤ) (h : p + q = n) (f : gradedLineDeg k deg a a' p)
          (g : gradedLineDeg k deg b b' q),
        Subtype.val (S.tensorHom p q n h f g :
            gradedLineDeg k deg (S.tensorObj a b) (S.tensorObj a' b') n) =
          gradedLineSign k (q * deg a) * (f * g)) ∧
      (∀ a b : M, Subtype.val (S.braiding a b :
          gradedLineDeg k deg (S.tensorObj a b) (S.tensorObj b a) 0) =
        gradedLineSign k (deg a * deg b)) ∧
      ∀ a b c : M, Subtype.val (S.associator a b c :
        gradedLineDeg k deg (S.tensorObj (S.tensorObj a b) c)
          (S.tensorObj a (S.tensorObj b c)) 0) = 1 :=
  ⟨gradedLineSymmetricMonoidal k deg, fun _ _ ↦ rfl,
    fun _ _ _ _ _ _ _ h f g ↦ coe_gradedLineTensorHom h f g,
    fun a b ↦ coe_gradedLineBraiding a b, fun a b c ↦ coe_gradedLineAssociator a b c⟩

end GradedLine

section GradedLineInt

variable {k : Type} [CommRing k]

/-- The axioms force the Koszul sign of the symmetry: in a differential graded symmetric
monoidal structure on the graded lines `k[n]`, `n : ℤ`, whose tensor product of morphisms is
`f ⊗ g = (-1) ^ (|g| a) f g`, the symmetry of `k[a]` and `k[b]` is `(-1) ^ (a b)` times that of
`k[0]` and `k[0]`. -/
theorem braiding_gradedLine_int (S : SymmetricMonoidal k (GradedLineObj (AddHom.id ℤ)))
    (hT : ∀ (a a' b b' p q n : ℤ) (h : p + q = n) (f : gradedLineDeg k (AddHom.id ℤ) a a' p)
      (g : gradedLineDeg k (AddHom.id ℤ) b b' q),
      Subtype.val (S.tensorHom p q n h f g :
          gradedLineDeg k (AddHom.id ℤ) (S.tensorObj a b) (S.tensorObj a' b') n) =
        gradedLineSign k (q * a) * (f * g)) (a b : ℤ) :
    Subtype.val (S.braiding a b :
        gradedLineDeg k (AddHom.id ℤ) (S.tensorObj a b) (S.tensorObj b a) 0) =
      gradedLineSign k (a * b) * Subtype.val (S.braiding (0 : ℤ) (0 : ℤ) :
        gradedLineDeg k (AddHom.id ℤ) (S.tensorObj (0 : ℤ) (0 : ℤ))
          (S.tensorObj (0 : ℤ) (0 : ℤ)) 0) := by
  have h := congrArg Subtype.val (S.braiding_naturality a b (a + b) rfl (add_comm b a)
    (gradedLineOne (k := k) (deg := AddHom.id ℤ) 0 a a (sub_zero a).symm)
    (gradedLineOne (k := k) (deg := AddHom.id ℤ) 0 b b (sub_zero b).symm))
  have h' := h.trans (coe_negOnePow_smul (a * b) _)
  have e₁ := hT 0 a 0 b a b (a + b) rfl (gradedLineOne 0 a a (sub_zero a).symm)
    (gradedLineOne 0 b b (sub_zero b).symm)
  have e₂ := hT 0 b 0 a b a (a + b) (add_comm b a) (gradedLineOne 0 b b (sub_zero b).symm)
    (gradedLineOne 0 a a (sub_zero a).symm)
  simp only [coe_gradedLineOne, mul_zero, gradedLineSign_zero, mul_one] at e₁ e₂
  have h'' : Subtype.val (S.braiding a b :
        gradedLineDeg k (AddHom.id ℤ) (S.tensorObj a b) (S.tensorObj b a) 0) *
      Subtype.val (S.tensorHom a b (a + b) rfl (gradedLineOne 0 a a (sub_zero a).symm)
        (gradedLineOne 0 b b (sub_zero b).symm) :
          gradedLineDeg k (AddHom.id ℤ) (S.tensorObj (0 : ℤ) (0 : ℤ)) (S.tensorObj a b) (a + b)) =
      gradedLineSign k (a * b) *
        (Subtype.val (S.tensorHom b a (a + b) (add_comm b a)
          (gradedLineOne 0 b b (sub_zero b).symm) (gradedLineOne 0 a a (sub_zero a).symm) :
            gradedLineDeg k (AddHom.id ℤ) (S.tensorObj (0 : ℤ) (0 : ℤ)) (S.tensorObj b a) (a + b)) *
          Subtype.val (S.braiding (0 : ℤ) (0 : ℤ) :
            gradedLineDeg k (AddHom.id ℤ) (S.tensorObj (0 : ℤ) (0 : ℤ))
              (S.tensorObj (0 : ℤ) (0 : ℤ)) 0)) := h'
  rw [e₁, e₂, mul_one, one_mul] at h''
  exact h''

/-- A differential graded symmetric monoidal category with a unit: in a structure on the graded
lines `k[n]`, `n : ℤ`, with `k[m] ⊗ k[n] = k[m + n]` and `f ⊗ g = (-1) ^ (|g| a) f g`, the line
`k[0]` is a unit: `k[0] ⊗ k[a] = k[a] = k[a] ⊗ k[0]`, and `1 ⊗ f = f = f ⊗ 1` for the identity
`1` of `k[0]`. -/
theorem gradedLine_int_unit (S : SymmetricMonoidal k (GradedLineObj (AddHom.id ℤ)))
    (hS : ∀ a b : ℤ, S.tensorObj a b = a + b)
    (hT : ∀ (a a' b b' p q n : ℤ) (h : p + q = n) (f : gradedLineDeg k (AddHom.id ℤ) a a' p)
      (g : gradedLineDeg k (AddHom.id ℤ) b b' q),
      Subtype.val (S.tensorHom p q n h f g :
          gradedLineDeg k (AddHom.id ℤ) (S.tensorObj a b) (S.tensorObj a' b') n) =
        gradedLineSign k (q * a) * (f * g)) (a a' q : ℤ)
    (f : gradedLineDeg k (AddHom.id ℤ) a a' q) :
    S.tensorObj (0 : ℤ) a = a ∧ S.tensorObj a (0 : ℤ) = a ∧
      Subtype.val (S.tensorHom 0 q q (zero_add q) (gradedLineId (0 : ℤ)) f :
          gradedLineDeg k (AddHom.id ℤ) (S.tensorObj (0 : ℤ) a) (S.tensorObj (0 : ℤ) a') q) = f ∧
      Subtype.val (S.tensorHom q 0 q (add_zero q) f (gradedLineId (0 : ℤ)) :
          gradedLineDeg k (AddHom.id ℤ) (S.tensorObj a (0 : ℤ)) (S.tensorObj a' (0 : ℤ)) q) =
        f := by
  refine ⟨(hS 0 a).trans (zero_add a), (hS a 0).trans (add_zero a), ?_, ?_⟩
  · rw [hT, mul_zero, gradedLineSign_zero, coe_gradedLineId, one_mul, one_mul]
  · rw [hT, zero_mul, gradedLineSign_zero, coe_gradedLineId, one_mul, mul_one]

/-- The graded lines `ℚ[n]` with the Koszul sign in the tensor product of morphisms but with
the symmetry `1`, without its sign, are refused: the symmetry of `ℚ[1]` with itself has to be
`-1`. -/
theorem not_exists_symmetricMonoidal_gradedLine_braiding_one :
    ¬ ∃ S : SymmetricMonoidal ℚ (GradedLineObj (AddHom.id ℤ)),
      (∀ (a a' b b' p q n : ℤ) (h : p + q = n) (f : gradedLineDeg ℚ (AddHom.id ℤ) a a' p)
        (g : gradedLineDeg ℚ (AddHom.id ℤ) b b' q),
        Subtype.val (S.tensorHom p q n h f g :
            gradedLineDeg ℚ (AddHom.id ℤ) (S.tensorObj a b) (S.tensorObj a' b') n) =
          gradedLineSign ℚ (q * a) * (f * g)) ∧
      ∀ a b : ℤ, Subtype.val (S.braiding a b :
        gradedLineDeg ℚ (AddHom.id ℤ) (S.tensorObj a b) (S.tensorObj b a) 0) = 1 := by
  rintro ⟨S, hT, hB⟩
  have h := braiding_gradedLine_int S hT 1 1
  rw [hB, hB, mul_one, gradedLineSign_of_odd (by decide)] at h
  norm_num at h

/-- The graded lines `ℚ[n]` with the tensor product of morphisms `f ⊗ g = f g`, without the
Koszul sign, are refused: the interchange law fails for morphisms of odd degrees. -/
theorem not_exists_symmetricMonoidal_gradedLine_tensorHom_mul :
    ¬ ∃ S : SymmetricMonoidal ℚ (GradedLineObj (AddHom.id ℤ)),
      ∀ (a a' b b' p q n : ℤ) (h : p + q = n) (f : gradedLineDeg ℚ (AddHom.id ℤ) a a' p)
        (g : gradedLineDeg ℚ (AddHom.id ℤ) b b' q),
        Subtype.val (S.tensorHom p q n h f g :
            gradedLineDeg ℚ (AddHom.id ℤ) (S.tensorObj a b) (S.tensorObj a' b') n) = f * g := by
  rintro ⟨S, hT⟩
  have h := congrArg Subtype.val (S.tensorHom_comp 0 1 1 0 1 1 1 1 2 rfl rfl rfl rfl rfl rfl
    (gradedLineOne (k := ℚ) (deg := AddHom.id ℤ) 1 1 0 rfl)
    (gradedLineOne (k := ℚ) (deg := AddHom.id ℤ) 0 1 1 rfl)
    (gradedLineOne (k := ℚ) (deg := AddHom.id ℤ) 0 1 1 rfl)
    (gradedLineOne (k := ℚ) (deg := AddHom.id ℤ) 0 0 0 rfl))
  have h' := h.trans (coe_negOnePow_smul (1 * 1) _)
  have e₁ := hT 1 1 0 1 0 1 1 rfl (gradedLineOne 1 1 0 rfl) (gradedLineOne 0 1 1 rfl)
  have e₂ := hT 0 1 0 0 1 0 1 rfl (gradedLineOne 0 1 1 rfl) (gradedLineOne 0 0 0 rfl)
  have e₃ := hT 0 1 0 1 1 1 2 rfl
    (gradedLineComp (zero_add 1) (gradedLineOne 1 1 0 rfl) (gradedLineOne 0 1 1 rfl))
    (gradedLineComp (add_zero 1) (gradedLineOne 0 1 1 rfl) (gradedLineOne 0 0 0 rfl))
  simp only [coe_gradedLineOne, coe_gradedLineComp, mul_one] at e₁ e₂ e₃
  have h'' : Subtype.val (S.tensorHom 0 1 1 rfl (gradedLineOne 1 1 0 rfl)
        (gradedLineOne 0 1 1 rfl) :
          gradedLineDeg ℚ (AddHom.id ℤ) (S.tensorObj (1 : ℤ) (0 : ℤ))
            (S.tensorObj (1 : ℤ) (1 : ℤ)) 1) *
      Subtype.val (S.tensorHom 1 0 1 rfl (gradedLineOne 0 1 1 rfl) (gradedLineOne 0 0 0 rfl) :
          gradedLineDeg ℚ (AddHom.id ℤ) (S.tensorObj (0 : ℤ) (0 : ℤ))
            (S.tensorObj (1 : ℤ) (0 : ℤ)) 1) =
      gradedLineSign ℚ (1 * 1) *
        Subtype.val (S.tensorHom 1 1 2 rfl
          (gradedLineComp (zero_add 1) (gradedLineOne 1 1 0 rfl) (gradedLineOne 0 1 1 rfl))
          (gradedLineComp (add_zero 1) (gradedLineOne 0 1 1 rfl) (gradedLineOne 0 0 0 rfl)) :
            gradedLineDeg ℚ (AddHom.id ℤ) (S.tensorObj (0 : ℤ) (0 : ℤ))
              (S.tensorObj (1 : ℤ) (1 : ℤ)) 2) := h'
  rw [e₁, e₂, e₃, gradedLineSign_of_odd (by decide)] at h''
  norm_num at h''

end GradedLineInt

section GradedLinePNat

/-- The degree `n ↦ n` of the graded lines `k[n]`, `n = 1, 2, …`, of positive degrees. -/
def pnatDeg : AddHom ℕ+ ℤ :=
  ⟨fun n ↦ (n : ℕ), fun m n ↦ by rw [PNat.add_coe, Nat.cast_add]⟩

/-- A differential graded symmetric monoidal category without unit: in a structure on the graded
lines `ℚ[n]`, `n = 1, 2, …`, of positive degrees, with `ℚ[m] ⊗ ℚ[n] = ℚ[m + n]`, no morphisms
`e ⊗ a → a` and `a → e ⊗ a` of degree `0` compose to the identity of `a`. Such structures exist,
by `exists_symmetricMonoidal_gradedLine`. -/
theorem gradedLine_pnat_no_unit (S : SymmetricMonoidal ℚ (GradedLineObj pnatDeg))
    (hS : ∀ a b : ℕ+, S.tensorObj a b = a + b) (e a : ℕ+)
    (l : gradedLineDeg ℚ pnatDeg (S.tensorObj e a) a 0)
    (l' : gradedLineDeg ℚ pnatDeg a (S.tensorObj e a) 0) :
    gradedLineComp (zero_add 0) l l' ≠ gradedLineId a := fun h ↦ by
  have he : 0 < pnatDeg e := Int.natCast_pos.2 e.pos
  have hl : (l : ℚ) = 0 := l.2 (by rw [hS, map_add]; omega)
  have h' : (l : ℚ) * l' = 1 := congrArg Subtype.val h
  rw [hl, zero_mul] at h'
  exact zero_ne_one h'

end GradedLinePNat

section DualNumber

variable {k : Type u} [CommRing k]

/-- The dual numbers `k[ε]` with `d ε = c`, a graded commutative differential graded algebra, as
a differential graded symmetric monoidal category with one object: the tensor product of
morphisms is their product, and the associativity and symmetry isomorphisms are `1`. Here the
differential is not zero. -/
@[reducible]
noncomputable def dualNumberSymmetricMonoidal (c : k) :
    SymmetricMonoidal k (DualNumberObj c) where
  tensorObj _ _ := .pt
  tensorHom _ _ _ h := dualNumberComp h
  d_tensorHom _ _ _ h f g := dualNumberDif_comp c h (by omega) (by omega) (by omega) f g
  tensorHom_id _ _ := Subtype.ext (one_mul _)
  tensorHom_comp _ _ _ _ _ _ _ _ _ hm hm' h₁ h₂ h h' f g f' g' :=
    dualNumberComp_interchange hm hm' h₁ h₂ h h' f g f' g'
  associator _ _ _ := dualNumberOne
  associatorInv _ _ _ := dualNumberOne
  d_associator _ _ _ n := dualNumberDif_one c n
  associatorInv_comp_associator _ _ _ := Subtype.ext (one_mul _)
  associator_comp_associatorInv _ _ _ := Subtype.ext (one_mul _)
  associator_naturality _ _ _ _ _ _ hm hm' h h' f g e :=
    dualNumberOne_comp_assoc hm hm' h h' f g e
  braiding _ _ := dualNumberOne
  d_braiding _ _ n := dualNumberDif_one c n
  braiding_comp_braiding _ _ := Subtype.ext (one_mul _)
  braiding_naturality _ _ _ h h' f g := dualNumberOne_comp_comm h h' f g
  pentagon _ _ _ _ := dualNumberOne_pentagon
  hexagon _ _ _ := dualNumberOne_hexagon

/-- The dual numbers carry a differential graded symmetric monoidal structure whose tensor
product of morphisms is the product of dual numbers. -/
theorem exists_symmetricMonoidal_dualNumber (c : k) :
    ∃ S : SymmetricMonoidal k (DualNumberObj c),
      ∀ (p q n : ℤ) (h : p + q = n) (f : dualNumberDeg k p) (g : dualNumberDeg k q),
        Subtype.val (S.tensorHom (X := .pt) (X' := .pt) (Y := .pt) (Y' := .pt) p q n h f g :
          dualNumberDeg k n) = (f : DualNumber k) * g :=
  ⟨dualNumberSymmetricMonoidal c, fun _ _ _ h f g ↦ coe_dualNumberComp h f g⟩

end DualNumber

section OfChainDGCategory

open ChainDGCategory

variable (R : Type w) [CommRing R] (C : Type u) [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C] [DGSymmetricMonoidalCategory R C]

/-- The link with the graded form `DGSymmetricMonoidalCategory` of the notion, on a linear
category whose morphism modules are graded: such a structure is a differential graded symmetric
monoidal structure on the same category enriched in chain complexes, with the same tensor
products and the same associativity and symmetry isomorphisms. -/
@[reducible]
noncomputable def symmetricMonoidalOfChain : SymmetricMonoidal R (Enriched C) where
  tensorObj (X Y : C) := (DGSymmetricMonoidalCategory.tensorObj X Y : C)
  tensorHom _ _ _ h := homTensor (C := C) h
  d_tensorHom _ _ _ h f g := homDif_homTensor (C := C) h (by omega) (by omega) (by omega) f g
  tensorHom_id (X Y : C) := Subtype.ext (DGSymmetricMonoidalCategory.tensorHom_id X Y)
  tensorHom_comp _ _ _ _ _ _ _ _ _ hm hm' h₁ h₂ h h' f g f' g' :=
    homComp_homTensor (C := C) hm hm' h₁ h₂ h h' f g f' g'
  associator (X Y Z : C) := homAssociator X Y Z
  associatorInv (X Y Z : C) := homAssociatorInv X Y Z
  d_associator (X Y Z : C) n :=
    homDif_eq_zero_of_closedDegZero (DGSymmetricMonoidalCategory.associator_mem X Y Z) n
  associatorInv_comp_associator (X Y Z : C) :=
    Subtype.ext (DGSymmetricMonoidalCategory.associator X Y Z).hom_inv_id
  associator_comp_associatorInv (X Y Z : C) :=
    Subtype.ext (DGSymmetricMonoidalCategory.associator X Y Z).inv_hom_id
  associator_naturality _ _ _ _ _ _ hm hm' h h' f g e := 
    homComp_homAssociator (C := C) hm hm' h h' f g e
  braiding (X Y : C) := homBraiding X Y
  d_braiding (X Y : C) n :=
    homDif_eq_zero_of_closedDegZero (DGSymmetricMonoidalCategory.braiding_mem X Y) n
  braiding_comp_braiding (X Y : C) := Subtype.ext (DGSymmetricMonoidalCategory.symmetry X Y)
  braiding_naturality _ _ _ h h' f g := homComp_homBraiding (C := C) h h' f g
  pentagon (W X Y Z : C) := Subtype.ext
    ((DGSymmetricMonoidalCategory.pentagon W X Y Z).symm.trans (Category.assoc _ _ _).symm)
  hexagon (X Y Z : C) := Subtype.ext (((Category.assoc _ _ _).trans
    (DGSymmetricMonoidalCategory.hexagon X Y Z)).trans (Category.assoc _ _ _).symm)

/-- The structure `symmetricMonoidalOfChain` has the tensor products and the associativity and
symmetry isomorphisms of the `DGSymmetricMonoidalCategory`. -/
theorem symmetricMonoidalOfChain_apply {X X' Y Y' : C} (Z : C) (p q n : ℤ) (h : p + q = n)
    (f : homDeg X X' p) (g : homDeg Y Y' q) :
    (symmetricMonoidalOfChain R C).tensorObj X Y = DGSymmetricMonoidalCategory.tensorObj X Y ∧
      Subtype.val ((symmetricMonoidalOfChain R C).tensorHom p q n h f g :
          homDeg (C := C) ((symmetricMonoidalOfChain R C).tensorObj X Y)
            ((symmetricMonoidalOfChain R C).tensorObj X' Y') n) =
        DGSymmetricMonoidalCategory.tensorHom (f : X ⟶ X') (g : Y ⟶ Y') ∧
      Subtype.val ((symmetricMonoidalOfChain R C).associator X Y Z :
          homDeg (C := C) ((symmetricMonoidalOfChain R C).tensorObj
              ((symmetricMonoidalOfChain R C).tensorObj X Y) Z)
            ((symmetricMonoidalOfChain R C).tensorObj X
              ((symmetricMonoidalOfChain R C).tensorObj Y Z)) 0) =
        (DGSymmetricMonoidalCategory.associator X Y Z).hom ∧
      Subtype.val ((symmetricMonoidalOfChain R C).braiding X Y :
          homDeg (C := C) ((symmetricMonoidalOfChain R C).tensorObj X Y)
            ((symmetricMonoidalOfChain R C).tensorObj Y X) 0) =
        (DGSymmetricMonoidalCategory.braiding X Y).hom :=
  ⟨rfl, rfl, rfl, rfl⟩

end OfChainDGCategory

end SymmetricMonoidalSanity

end EnrichedDGCategory

end CategoryTheory

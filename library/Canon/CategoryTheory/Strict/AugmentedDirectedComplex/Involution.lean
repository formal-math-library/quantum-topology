import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Algebra.Homology.Augment

open CategoryTheory

/-- An *augmented directed complex* `(A, ∂, ε, B)`: a chain complex of abelian groups in
non-negative degrees with an augmentation `ε : A_0 → ℤ` (`ε ∘ ∂_1 = 0`) and a graded submonoid
`B ⊆ A` with `ε(B_0) ⊆ ℕ`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 2.6.12.
Catalogue: ht-def-augmented-directed-complex. -/
structure AugmentedDirectedComplex where
  /-- The underlying chain complex `(A, ∂)`. -/
  complex : ChainComplex AddCommGrpCat.{0} ℕ
  /-- The augmentation `ε : A_0 → ℤ`. -/
  augmentation : complex.X 0 ⟶ AddCommGrpCat.of ℤ
  d_comp_augmentation : complex.d 1 0 ≫ augmentation = 0
  /-- The graded submonoid `B`. -/
  submonoid : ∀ n, AddSubmonoid (complex.X n)
  augmentation_nonneg : ∀ x ∈ submonoid 0, 0 ≤ augmentation.hom x

namespace AugmentedDirectedComplex

/-- A *map of augmented directed complexes*: a chain map commuting with the augmentations and
sending `B_n` into `B'_n`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 2.6.12.
Catalogue: ht-def-augmented-directed-complex. -/
@[ext]
structure Hom (A A' : AugmentedDirectedComplex) where
  /-- The underlying chain map. -/
  hom : A.complex ⟶ A'.complex
  comp_augmentation : hom.f 0 ≫ A'.augmentation = A.augmentation
  map_submonoid : ∀ n, ∀ x ∈ A.submonoid n, (hom.f n).hom x ∈ A'.submonoid n

/-- The category `ADC` of augmented directed complexes.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 2.6.12.
Catalogue: ht-def-augmented-directed-complex. -/
instance : Category AugmentedDirectedComplex where
  Hom := Hom
  id A := ⟨𝟙 A.complex, Category.id_comp _, fun _ _ hx => hx⟩
  comp f g := ⟨f.hom ≫ g.hom, by
      rw [HomologicalComplex.comp_f, Category.assoc, g.comp_augmentation, f.comp_augmentation],
    fun n x hx => g.map_submonoid n _ (f.map_submonoid n x hx)⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

/-- Rescale each differential `∂_n` of `A` by a sign `s n`, keeping groups, augmentation and
submonoid: the common construction behind `A^op` and `A^co`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition A.1.1(1).
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition A.1.1(2).
Catalogue: ht-con-op-involution-on-augmented-directed-complexes. -/
def twistObj (s : ℕ → ℤ) (A : AugmentedDirectedComplex) : AugmentedDirectedComplex where
  complex :=
    { X := A.complex.X
      d := fun i j => s i • A.complex.d i j
      shape := fun i j h => by rw [A.complex.shape i j h, smul_zero]
      d_comp_d' := fun i j k _ _ => by
        rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, A.complex.d_comp_d, smul_zero,
          smul_zero] }
  augmentation := A.augmentation
  d_comp_augmentation := by
    rw [Preadditive.zsmul_comp, A.d_comp_augmentation, smul_zero]
  submonoid := A.submonoid
  augmentation_nonneg := A.augmentation_nonneg

/-- The differentials of the twisted complex are the rescaled differentials.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition A.1.1(1).
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition A.1.1(2).
Catalogue: ht-con-op-involution-on-augmented-directed-complexes. -/
@[simp]
lemma twistObj_d (s : ℕ → ℤ) (A : AugmentedDirectedComplex) (i j : ℕ) :
    (twistObj s A).complex.d i j = s i • A.complex.d i j := rfl

/-- `twistObj s` as an endofunctor of `ADC`, the identity on underlying maps.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition A.1.1(1).
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition A.1.1(2).
Catalogue: ht-con-op-involution-on-augmented-directed-complexes. -/
def twistDifferential (s : ℕ → ℤ) : AugmentedDirectedComplex ⥤ AugmentedDirectedComplex where
  obj := twistObj s
  map {A A'} f :=
    ⟨{ f := f.hom.f
       comm' := fun i j _ => by
         rw [twistObj_d, twistObj_d]
         exact (Preadditive.comp_zsmul (f.hom.f i) (A'.complex.d i j) (s i)).trans
           ((congrArg (s i • ·) (f.hom.comm i j)).trans
             (Preadditive.zsmul_comp (A.complex.d i j) (f.hom.f j) (s i)).symm) },
      f.comp_augmentation, f.map_submonoid⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The *op involution* on augmented directed complexes: `∂_n ↦ (-1)^n ∂_n` (reversing the
odd-dimensional cells); groups, submonoid and augmentation unchanged, identity on maps.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition A.1.1(1).
Catalogue: ht-con-op-involution-on-augmented-directed-complexes. -/
def opFunctor : AugmentedDirectedComplex ⥤ AugmentedDirectedComplex :=
  twistDifferential fun n => (-1) ^ n

/-- The *co involution* on augmented directed complexes: `∂_n ↦ (-1)^(n+1) ∂_n` (reversing the
even-dimensional cells); groups, submonoid and augmentation unchanged, identity on maps.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition A.1.1(2).
Catalogue: ht-con-co-involution-on-augmented-directed-complexes. -/
def coFunctor : AugmentedDirectedComplex ⥤ AugmentedDirectedComplex :=
  twistDifferential fun n => (-1) ^ (n + 1)

variable (A : AugmentedDirectedComplex)

/-- `A^op`, the op involution applied to `A`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition A.1.1(1).
Catalogue: ht-con-op-involution-on-augmented-directed-complexes. -/
abbrev op : AugmentedDirectedComplex := opFunctor.obj A

/-- `A^co`, the co involution applied to `A`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition A.1.1(2).
Catalogue: ht-con-co-involution-on-augmented-directed-complexes. -/
abbrev co : AugmentedDirectedComplex := coFunctor.obj A

/-- The boundary `k ↦ k(⊤ - ⊥)` of `k` copies of the 1-cell of `λD¹`, into
`λ(∂D¹)_0 = ℤ⊥ ⊕ ℤ⊤ = ℤ × ℤ`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition A.3.1(1).
Catalogue: ht-con-suspension-complex-of-an-augmented-directed-complex. -/
def suspensionBoundary : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of (ℤ × ℤ) :=
  AddCommGrpCat.ofHom ((-AddMonoidHom.id ℤ).prod (AddMonoidHom.id ℤ))

/-- The augmentation `p⊥ + q⊤ ↦ p + q` of `λ(∂D¹)_0 = ℤ × ℤ`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition A.3.1(1).
Catalogue: ht-con-suspension-complex-of-an-augmented-directed-complex. -/
def suspensionAugmentation : AddCommGrpCat.of (ℤ × ℤ) ⟶ AddCommGrpCat.of ℤ :=
  AddCommGrpCat.ofHom ((AddMonoidHom.id ℤ).coprod (AddMonoidHom.id ℤ))

/-- The *suspension complex* `S(A) = (A ⊗ λD¹) ⊔_{A ⊗ λ∂D¹} λ∂D¹`, in its explicit model:
`S(A)_0 = ℤ⊥ ⊕ ℤ⊤`, `S(A)_{n+1} = A_n`, `∂_1 a = ε(a)(⊤ - ⊥)`, `∂_{n+2} = ∂_{n+1}`,
`ε(p⊥ + q⊤) = p + q`, `B_0 = ℕ⊥ + ℕ⊤`, `B_{n+1} = B_n`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition A.3.1(1).
Catalogue: ht-con-suspension-complex-of-an-augmented-directed-complex. -/
def suspension : AugmentedDirectedComplex where
  complex := A.complex.augment (A.augmentation ≫ suspensionBoundary) (by
    rw [← Category.assoc, A.d_comp_augmentation, Limits.zero_comp])
  augmentation := suspensionAugmentation
  d_comp_augmentation := by
    have h : suspensionBoundary ≫ suspensionAugmentation = 0 :=
      AddCommGrpCat.ext fun k => show -k + k = 0 from neg_add_cancel k
    rw [ChainComplex.augment_d_one_zero]
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun g => A.augmentation ≫ g) h).trans Limits.comp_zero)
  submonoid
    | 0 =>
      { carrier := {p : ℤ × ℤ | 0 ≤ p.1 ∧ 0 ≤ p.2}
        add_mem' := fun ha hb => ⟨add_nonneg ha.1 hb.1, add_nonneg ha.2 hb.2⟩
        zero_mem' := ⟨le_rfl, le_rfl⟩ }
    | n + 1 => A.submonoid n
  augmentation_nonneg := fun (x : ℤ × ℤ) hx => add_nonneg hx.1 hx.2

/-- The *co-suspension complex* `S̄(A) = S(A^co)^co`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition A.3.1(2).
Catalogue: ht-con-co-suspension-complex-of-an-augmented-directed-complex. -/
def coSuspension : AugmentedDirectedComplex := A.co.suspension.co

end AugmentedDirectedComplex

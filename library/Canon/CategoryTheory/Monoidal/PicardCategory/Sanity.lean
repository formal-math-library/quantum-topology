import Canon.CategoryTheory.Monoidal.PicardCategory
import Canon.Models.CategoryTheory.SignedLine
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.CategoryTheory.Monoidal.Discrete

namespace CategoryTheory.PicardCategorySanity

open MonoidalCategory

universe v u

section Laws

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [SymmetricCategory A]
  [IsPicardCategory A]

/-- In a Picard category every morphism is an isomorphism. -/
theorem isIso_hom {a b : A} (f : a ⟶ b) : IsIso f :=
  IsGroupoid.all_isIso f

/-- The inverse of an object is an inverse on both sides. -/
theorem exists_tensor_iso_unit_both (a : A) :
    ∃ a' : A, Nonempty (a ⊗ a' ≅ 𝟙_ A) ∧ Nonempty (a' ⊗ a ≅ 𝟙_ A) := by
  obtain ⟨a', ⟨e⟩⟩ := IsPicardCategory.exists_tensor_iso_unit a
  exact ⟨a', ⟨e⟩, ⟨β_ a' a ≪≫ e⟩⟩

/-- Division: for objects `a` and `b` some object `c` has `a ⊗ c ≅ b`. -/
theorem exists_tensor_iso (a b : A) : ∃ c : A, Nonempty (a ⊗ c ≅ b) := by
  obtain ⟨a', ⟨e⟩⟩ := IsPicardCategory.exists_tensor_iso_unit a
  exact ⟨a' ⊗ b, ⟨(α_ a a' b).symm ≪≫ whiskerRightIso e b ≪≫ λ_ b⟩⟩

end Laws

/-- In any monoidal category with a symmetry, two inverses of one object are isomorphic. -/
theorem nonempty_iso_of_tensor_iso_unit {A : Type u} [Category.{v} A] [MonoidalCategory A]
    [SymmetricCategory A] (a b c : A) (e : a ⊗ b ≅ 𝟙_ A) (e' : a ⊗ c ≅ 𝟙_ A) : Nonempty (b ≅ c) :=
  ⟨(λ_ b).symm ≪≫ whiskerRightIso (β_ c a ≪≫ e').symm b ≪≫ α_ c a b ≪≫ whiskerLeftIso c e ≪≫ ρ_ c⟩

section Discrete

/-- The discrete monoidal category of a commutative monoid is symmetric. -/
@[reducible] def discreteSymmetric (M : Type u) [CommMonoid M] :
    SymmetricCategory (Discrete M) where
  symmetry _ _ := Subsingleton.elim _ _

attribute [local instance] discreteSymmetric

/-- Example: a commutative group, as a discrete monoidal category, is a Picard category. -/
theorem isPicardCategory_discrete (G : Type u) [CommGroup G] : IsPicardCategory (Discrete G) where
  all_isIso _ := inferInstance
  exists_tensor_iso_unit a := ⟨⟨a.as⁻¹⟩, ⟨Discrete.eqToIso (mul_inv_cancel a.as)⟩⟩

/-- The discrete Picard category of a commutative group is strictly commutative: the symmetry of
`a ⊗ a` is the identity. -/
theorem braiding_self_discrete (G : Type u) [CommGroup G] (a : Discrete G) :
    (β_ a a).hom = 𝟙 (a ⊗ a) :=
  Subsingleton.elim _ _

/-- Non-example: the natural numbers under addition form a discrete symmetric monoidal groupoid
that is not a Picard category, since `1` has no inverse. -/
theorem not_isPicardCategory_discrete_nat :
    ¬ IsPicardCategory (Discrete (Multiplicative ℕ)) := by
  intro h
  obtain ⟨a', ⟨e⟩⟩ := h.exists_tensor_iso_unit ⟨Multiplicative.ofAdd 1⟩
  have h1 : Multiplicative.ofAdd 1 * a'.as = 1 := Discrete.eq_of_hom e.hom
  have h2 : 1 + Multiplicative.toAdd a'.as = 0 := congrArg Multiplicative.toAdd h1
  omega

end Discrete

/-- Non-example: abelian groups with the tensor product form a symmetric monoidal category that is
not a Picard category: the zero map of `ℤ` is not invertible. -/
theorem not_isPicardCategory_moduleCat : ¬ IsPicardCategory (ModuleCat.{0} ℤ) := by
  intro h
  have hiso : IsIso (0 : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) := h.all_isIso _
  have h0 : (0 : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) = 𝟙 _ := by
    rw [← IsIso.hom_inv_id (0 : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ), Limits.zero_comp]
  have h1 := congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => f.hom (1 : ℤ)) h0
  simp at h1

/-- The integers as a category with an arrow `a ⟶ b` exactly when `a ≤ b`. -/
structure Level where
  /-- The underlying integer. -/
  val : ℤ

instance : Category Level where
  Hom a b := PLift (a.val ≤ b.val)
  id a := ⟨le_refl a.val⟩
  comp f g := ⟨le_trans f.down g.down⟩

instance (a b : Level) : Subsingleton (a ⟶ b) :=
  inferInstanceAs (Subsingleton (PLift (a.val ≤ b.val)))

theorem Level.ext {a b : Level} (h : a.val = b.val) : a = b := by
  cases a
  cases b
  exact congrArg Level.mk h

/-- Addition of integers as a tensor product on `Level`. -/
instance : MonoidalCategory Level where
  tensorObj a b := ⟨a.val + b.val⟩
  whiskerLeft a _ _ f := ⟨Int.add_le_add_left f.down a.val⟩
  whiskerRight f c := ⟨Int.add_le_add_right f.down c.val⟩
  tensorUnit := ⟨0⟩
  associator a b c := eqToIso (Level.ext (add_assoc a.val b.val c.val))
  leftUnitor a := eqToIso (Level.ext (zero_add a.val))
  rightUnitor a := eqToIso (Level.ext (add_zero a.val))
  tensorHom_def := by intros; exact Subsingleton.elim _ _
  id_tensorHom_id := by intros; exact Subsingleton.elim _ _
  tensorHom_comp_tensorHom := by intros; exact Subsingleton.elim _ _
  whiskerLeft_id := by intros; exact Subsingleton.elim _ _
  id_whiskerRight := by intros; exact Subsingleton.elim _ _
  associator_naturality := by intros; exact Subsingleton.elim _ _
  leftUnitor_naturality := by intros; exact Subsingleton.elim _ _
  rightUnitor_naturality := by intros; exact Subsingleton.elim _ _
  pentagon := by intros; exact Subsingleton.elim _ _
  triangle := by intros; exact Subsingleton.elim _ _

instance : SymmetricCategory Level where
  braiding a b := eqToIso (Level.ext (add_comm a.val b.val))
  braiding_naturality_right := by intros; exact Subsingleton.elim _ _
  braiding_naturality_left := by intros; exact Subsingleton.elim _ _
  hexagon_forward := by intros; exact Subsingleton.elim _ _
  hexagon_reverse := by intros; exact Subsingleton.elim _ _
  symmetry := by intros; exact Subsingleton.elim _ _

/-- In the ordered group of integers every object is invertible. -/
theorem level_exists_tensor_iso_unit (a : Level) : ∃ a' : Level, Nonempty (a ⊗ a' ≅ 𝟙_ Level) :=
  ⟨⟨-a.val⟩, ⟨eqToIso (Level.ext (add_neg_cancel a.val))⟩⟩

/-- Non-example: the ordered group of integers is a symmetric monoidal category in which every
object is invertible, but it is not a Picard category: the arrow `0 ⟶ 1` has no inverse. -/
theorem not_isPicardCategory_level : ¬ IsPicardCategory Level := by
  intro h
  have f : (⟨0⟩ : Level) ⟶ ⟨1⟩ := ⟨by decide⟩
  have hiso : IsIso f := h.all_isIso f
  exact absurd (inv f).down (by decide)

section SignedLine

/-- Example: the signed lines (an even and an odd line, each with the automorphisms `1` and `-1`,
the symmetry of two odd lines being `-1`) form a Picard category; each line is its own inverse. -/
theorem isPicardCategory_signedLine : IsPicardCategory SignedLine where
  all_isIso := fun {_ _} f => ⟨⟨⟨f.1, f.2.symm⟩, Subtype.ext (Bool.xor_self f.1),
    Subtype.ext (Bool.xor_self f.1)⟩⟩
  exists_tensor_iso_unit a := ⟨a, ⟨SignedLine.isoMk false (Bool.xor_self a.odd)⟩⟩

/-- The Picard category of signed lines is not strictly commutative: the symmetry of the odd line
tensored with itself is `-1`, not the identity. -/
theorem braiding_self_signedLine_ne :
    IsPicardCategory SignedLine ∧
      (β_ (⟨true⟩ : SignedLine) ⟨true⟩).hom ≠ 𝟙 ((⟨true⟩ : SignedLine) ⊗ ⟨true⟩) :=
  ⟨isPicardCategory_signedLine, fun h => Bool.noConfusion (congrArg Subtype.val h)⟩

/-- Strict commutativity is an extra property, not part of the notion: some Picard category has
an object whose symmetry with itself is not the identity (the odd signed line). -/
theorem exists_isPicardCategory_braiding_self_ne :
    ∃ (A : Type) (_ : Category.{0} A) (_ : MonoidalCategory A) (_ : SymmetricCategory A),
      IsPicardCategory A ∧ ∃ a : A, (β_ a a).hom ≠ 𝟙 (a ⊗ a) :=
  ⟨SignedLine, inferInstance, inferInstance, inferInstance, isPicardCategory_signedLine, ⟨true⟩,
    fun h => Bool.noConfusion (congrArg Subtype.val h)⟩

end SignedLine

end CategoryTheory.PicardCategorySanity

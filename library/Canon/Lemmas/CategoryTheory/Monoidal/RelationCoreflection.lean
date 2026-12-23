import Mathlib.Data.Rel
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# A coreflection between algebras that is not a Morita equivalence

The relations on a type `S`, ordered by inclusion and multiplied by composition, form a thin
monoidal category in which the tensor product preserves colimits in each variable.  Its algebras
are the preorders on `S`.  For a point `p`, the relations `{(x, p)}` and `{(p, y)}` are bimodules
between the chaotic preorder and equality, adjoint to each other in the bicategory of algebras
and bimodules, with invertible unit; the counit is invertible only if `S` is the point `p`.
-/

universe u

open CategoryTheory MonoidalCategory Limits

namespace Canon

/-- The relations on `S`, ordered by inclusion. -/
def RelQuantale (S : Type u) : Type u := Set (S × S)

namespace RelQuantale

variable {S : Type u}

/-- Relations are ordered by inclusion. -/
instance : CompleteLattice (RelQuantale S) := inferInstanceAs (CompleteLattice (Set (S × S)))

/-- Composition of relations, in diagrammatic order. -/
def comp (R T : RelQuantale S) : RelQuantale S := SetRel.comp R T

/-- The relation of equality. -/
def one : RelQuantale S := (SetRel.id : SetRel S S)

/-- Composition of relations is monotone in both arguments. -/
theorem comp_mono {R R' T T' : RelQuantale S} (h : R ≤ R') (h' : T ≤ T') :
    comp R T ≤ comp R' T' :=
  SetRel.comp_subset_comp h h'

/-- The poset of relations on `S` is monoidal under composition, with unit the relation of
equality; every coherence law holds because the category is thin. -/
instance : MonoidalCategory (RelQuantale S) where
  tensorObj := comp
  whiskerLeft _ _ _ f := homOfLE (comp_mono le_rfl (leOfHom f))
  whiskerRight f _ := homOfLE (comp_mono (leOfHom f) le_rfl)
  tensorUnit := one
  associator R T U := eqToIso (SetRel.comp_assoc R T U)
  leftUnitor R := eqToIso (SetRel.id_comp R)
  rightUnitor R := eqToIso (SetRel.comp_id R)
  tensorHom_def _ _ := Subsingleton.elim _ _
  id_tensorHom_id _ _ := Subsingleton.elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

/-- The right residual `{(y, z) | ∀ x, (x, y) ∈ R → (x, z) ∈ U}` of `U` by `R`. -/
def residualLeft (R U : RelQuantale S) : RelQuantale S :=
  {q : S × S | ∀ x, (x, q.1) ∈ (show Set (S × S) from R) → (x, q.2) ∈ (show Set (S × S) from U)}

/-- The left residual `{(x, y) | ∀ z, (y, z) ∈ R → (x, z) ∈ U}` of `U` by `R`. -/
def residualRight (R U : RelQuantale S) : RelQuantale S :=
  {q : S × S | ∀ z, (q.2, z) ∈ (show Set (S × S) from R) → (q.1, z) ∈ (show Set (S × S) from U)}

/-- Composing with `R` on the left is left adjoint to the right residual by `R`. -/
theorem gc_comp_left (R : RelQuantale S) : GaloisConnection (comp R) (residualLeft R) :=
  fun _ _ => ⟨fun h q hq _ hx => h ⟨q.1, hx, hq⟩, fun h _ ⟨_, hx, hy⟩ => h hy _ hx⟩

/-- Composing with `R` on the right is left adjoint to the left residual by `R`. -/
theorem gc_comp_right (R : RelQuantale S) :
    GaloisConnection (fun T => comp T R) (residualRight R) :=
  fun _ _ => ⟨fun h q hq _ hz => h ⟨q.2, hq, hz⟩, fun h _ ⟨_, hx, hy⟩ => h hx _ hy⟩

/-- Tensoring with `R` on the left is a left adjoint, so it preserves colimits. -/
instance isLeftAdjoint_tensorLeft (R : RelQuantale S) : (tensorLeft R).IsLeftAdjoint :=
  ⟨_, ⟨(gc_comp_left R).adjunction.ofNatIsoLeft
    (NatIso.ofComponents (fun _ => Iso.refl _) fun _ => Subsingleton.elim _ _)⟩⟩

/-- Tensoring with `R` on the right is a left adjoint, so it preserves colimits. -/
instance isLeftAdjoint_tensorRight (R : RelQuantale S) : (tensorRight R).IsLeftAdjoint :=
  ⟨_, ⟨(gc_comp_right R).adjunction.ofNatIsoLeft
    (NatIso.ofComponents (fun _ => Iso.refl _) fun _ => Subsingleton.elim _ _)⟩⟩

section Coreflection

attribute [local instance] Bimod.monBicategory

variable (S) in
/-- The chaotic preorder on `S`, relating all pairs, as an algebra for composition. -/
def chaotic : Mon (RelQuantale S) :=
  @Mon.mk _ _ _ (⊤ : RelQuantale S)
    { one := homOfLE le_top
      mul := homOfLE le_top
      one_mul := Subsingleton.elim _ _
      mul_one := Subsingleton.elim _ _
      mul_assoc := Subsingleton.elim _ _ }

variable (S) in
/-- Equality on `S` as an algebra for composition: the unit object. -/
def discrete : Mon (RelQuantale S) := ⟨𝟙_ (RelQuantale S)⟩

variable (p : S)

/-- The relation `{(x, p)}`. -/
def columnRel : RelQuantale S := {q : S × S | q.2 = p}

/-- The relation `{(p, y)}`. -/
def rowRel : RelQuantale S := {q : S × S | q.1 = p}

/-- The relation `{(x, p)}`, a bimodule from the chaotic preorder to equality. -/
def column : chaotic S ⟶ discrete S where
  X := columnRel p
  actLeft := homOfLE fun _ ⟨_, _, h⟩ => h
  actRight := homOfLE fun _ ⟨_, h, h'⟩ => h'.symm.trans h
  one_actLeft := Subsingleton.elim _ _
  left_assoc := Subsingleton.elim _ _
  actRight_one := Subsingleton.elim _ _
  right_assoc := Subsingleton.elim _ _
  middle_assoc := Subsingleton.elim _ _

/-- The relation `{(p, y)}`, a bimodule from equality to the chaotic preorder. -/
def row : discrete S ⟶ chaotic S where
  X := rowRel p
  actLeft := homOfLE fun _ ⟨_, h, h'⟩ => h.trans h'
  actRight := homOfLE fun _ ⟨_, h, _⟩ => h
  one_actLeft := Subsingleton.elim _ _
  left_assoc := Subsingleton.elim _ _
  actRight_one := Subsingleton.elim _ _
  right_assoc := Subsingleton.elim _ _
  middle_assoc := Subsingleton.elim _ _

/-- Every pair `(x, y)` factors through `p`: `S × S ⊆ {(x, p)} ○ {(p, y)}`. -/
theorem top_le_comp_columnRel_rowRel : (⊤ : RelQuantale S) ≤ comp (columnRel p) (rowRel p) :=
  fun _ _ => ⟨p, rfl, rfl⟩

/-- The row of `p` followed by its column is `{(p, p)}`, inside equality. -/
theorem comp_rowRel_columnRel_le_one : comp (rowRel p) (columnRel p) ≤ one := by
  rintro ⟨x, z⟩ ⟨y, hx, hz⟩
  exact (hx.trans hz.symm : x = z)

/-- The column and the row of a point are adjoint bimodules: the unit is
`S × S ⊆ {(x, p)} ○ {(p, y)}` and the counit `{(p, y)} ○ {(x, p)} ⊆ Δ`. -/
noncomputable def columnAdjRow : Bicategory.Adjunction (column p) (row p) where
  unit :=
    { hom := homOfLE (top_le_comp_columnRel_rowRel p) ≫ coequalizer.π _ _
      left_act_hom := Subsingleton.elim _ _
      right_act_hom := Subsingleton.elim _ _ }
  counit :=
    { hom := coequalizer.desc (homOfLE (comp_rowRel_columnRel_le_one p)) (Subsingleton.elim _ _)
      left_act_hom := Subsingleton.elim _ _
      right_act_hom := Subsingleton.elim _ _ }
  left_triangle := Bimod.hom_ext _ _ (Subsingleton.elim _ _)
  right_triangle := Bimod.hom_ext _ _ (Subsingleton.elim _ _)

/-- The unit of the adjunction between the column and the row of a point is invertible. -/
instance isIso_columnAdjRow_unit : IsIso (columnAdjRow p).unit :=
  ⟨⟨{ hom := coequalizer.desc (homOfLE le_top) (Subsingleton.elim _ _)
      left_act_hom := Subsingleton.elim _ _
      right_act_hom := Subsingleton.elim _ _ },
    Bimod.hom_ext _ _ (Subsingleton.elim _ _), Bimod.hom_ext _ _ (Subsingleton.elim _ _)⟩⟩

/-- The composite of the row and the column of `p` is isomorphic to the identity bimodule of
equality only if `p` is the only point. -/
theorem eq_of_iso_row_comp_column (e : row p ≫ column p ≅ 𝟙 (discrete S)) (q : S) : q = p := by
  have h₁ : (one : RelQuantale S) ≤ Bimod.TensorBimod.X (row p) (column p) := leOfHom e.inv.hom
  have h₂ : Bimod.TensorBimod.X (row p) (column p) ≤ comp (rowRel p) (columnRel p) :=
    leOfHom (coequalizer.desc (𝟙 _) (Subsingleton.elim _ _))
  have h₃ : ((q, q) : S × S) ∈ (SetRel.id : SetRel S S) := rfl
  obtain ⟨_, h, _⟩ := h₂ (h₁ h₃)
  exact h

end Coreflection

end RelQuantale

end Canon

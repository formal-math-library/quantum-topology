import Canon.CategoryTheory.Monoidal.Rigid.RightDual
import Canon.Lemmas.CategoryTheory.GroupGradedObj.Monoidal
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# The grading of graded objects by their degree

For a finite group `G` and a monoidal preadditive category `V` with finite biproducts in which
idempotents split, the `G`-graded objects of `V` are graded by `G`: the component of `g` is
made of the objects concentrated in degree `g`, those whose projection of degree `g` is the
identity.  The group `G` need not be abelian, and the tensor product of objects of degrees `g`
and `h` has degree `g h`, in this order.

* `CategoryTheory.GroupGradedObj.degree`: the objects concentrated in one degree;
* `CategoryTheory.GroupGradedObj.degreeGrading`: the grading by degree.
-/

universe w v u

namespace CategoryTheory

open MonoidalCategory Limits

namespace GroupGradedObj

variable {G : Type w} [Group G] [Fintype G] [DecidableEq G] {V : Type u} [Category.{v} V]
  [Preadditive V] [MonoidalCategory V] [MonoidalPreadditive V] [HasFiniteBiproducts V]

/-- The graded objects concentrated in degree `g`: the projection of degree `g` is the
identity. -/
def degree (g : G) : ObjectProperty (GroupGradedObj G V) := fun X => X.proj g = 𝟙 X.obj

omit [Group G] [MonoidalCategory V] [MonoidalPreadditive V] [HasFiniteBiproducts V] in
/-- An object placed in degree `g` is concentrated in degree `g`. -/
theorem degree_single (g : G) (A : V) : degree g (single g A : GroupGradedObj G V) :=
  single_proj_self g A

omit [Group G] [MonoidalCategory V] [MonoidalPreadditive V] [HasFiniteBiproducts V] in
/-- A morphism between objects concentrated in different degrees vanishes. -/
theorem eq_zero_of_degree_of_ne {g h : G} (hgh : g ≠ h) {X Y : GroupGradedObj G V}
    (hX : degree g X) (hY : degree h Y) (f : X ⟶ Y) : f = 0 :=
  hom_ext (by
    rw [zero_val, ← Category.id_comp f.val, ← hX, f.comm g,
      proj_eq_zero_of_ne hY hgh, Limits.comp_zero])

omit [HasFiniteBiproducts V] in
/-- The tensor product of objects concentrated in degrees `g` and `h` is concentrated in
degree `g h`. -/
theorem degree_tensor {g h : G} {X Y : GroupGradedObj G V} (hX : degree g X)
    (hY : degree h Y) : degree (g * h) (X ⊗ Y) :=
  show tensorProj X Y (g * h) = 𝟙 (X.obj ⊗ Y.obj) by
    rw [tensorProj_of_left hX Y (g * h), inv_mul_cancel_left, hY, whiskerLeft_id]

omit [Group G] [MonoidalCategory V] [MonoidalPreadditive V] [HasFiniteBiproducts V] in
/-- The property of being concentrated in one degree is invariant under isomorphism. -/
theorem degree_of_iso (g : G) {X Y : GroupGradedObj G V} (e : X ≅ Y) (hX : degree g X) :
    degree g Y := by
  have h := e.hom.comm g
  rw [hX, Category.id_comp] at h
  have h' : e.inv.val ≫ e.hom.val = 𝟙 Y.obj := congrArg Hom.val e.inv_hom_id
  show Y.proj g = 𝟙 Y.obj
  rw [← Category.id_comp (Y.proj g), ← h', Category.assoc, ← h]

omit [Group G] [MonoidalCategory V] [MonoidalPreadditive V] in
/-- Every graded object is the direct sum of its homogeneous parts, each placed in its
degree, once idempotents split in `V`. -/
theorem exists_iso_biproduct_single [IsIdempotentComplete V] (X : GroupGradedObj G V) :
    ∃ Y : G → V, Nonempty (X ≅ ⨁ fun g => (single g (Y g) : GroupGradedObj G V)) := by
  choose Y i e hie hei using fun g =>
    IsIdempotentComplete.idempotents_split X.obj (X.proj g) (X.proj_comp_self g)
  have hi : ∀ g, i g ≫ X.proj g = i g := fun g => by
    rw [← hei, ← Category.assoc, hie, Category.id_comp]
  have he : ∀ g, X.proj g ≫ e g = e g := fun g => by
    rw [← hei, Category.assoc, hie, Category.comp_id]
  let b : Bicone fun g => (single g (Y g) : GroupGradedObj G V) :=
    { pt := X
      π := fun g => homMk (e g) fun h => by
        rw [single_proj]
        by_cases hh : h = g
        · subst hh
          rw [if_pos rfl, he, Category.comp_id]
        · rw [if_neg hh, Limits.comp_zero, ← he g, ← Category.assoc, X.proj_comp_of_ne hh,
            Limits.zero_comp]
      ι := fun g => homMk (i g) fun h => by
        rw [single_proj]
        by_cases hh : h = g
        · subst hh
          rw [if_pos rfl, hi, Category.id_comp]
        · rw [if_neg hh, Limits.zero_comp, ← hi g, Category.assoc,
            X.proj_comp_of_ne (Ne.symm hh), Limits.comp_zero]
      ι_π := fun g g' => hom_ext (by
        by_cases h : g = g'
        · subst h
          rw [dif_pos rfl, eqToHom_refl]
          exact hie g
        · rw [dif_neg h]
          show i g ≫ e g' = 0
          rw [← hi g, ← he g', Category.assoc, ← Category.assoc (X.proj g),
            X.proj_comp_of_ne h, Limits.zero_comp, Limits.comp_zero]) }
  have hb : b.IsBilimit := isBilimitOfTotal _ (hom_ext (by
    rw [sum_val]
    show ∑ g, e g ≫ i g = 𝟙 X.obj
    rw [Finset.sum_congr rfl fun g _ => hei g, X.sum_proj]))
  exact ⟨Y, ⟨biproduct.uniqueUpToIso _ hb⟩⟩

variable (G V) in
/-- The grading of the graded objects by their degree. -/
noncomputable def degreeGrading [IsIdempotentComplete V] :
    GroupGrading G (GroupGradedObj G V) where
  component := degree
  isClosedUnderIsomorphisms g := ⟨fun e hX => degree_of_iso g e hX⟩
  containsZero g := ⟨⟨single g (⨁ fun _ : Empty => 𝟙_ V),
    (IsZero.iff_id_eq_zero _).2 (hom_ext
      (biproduct.hom_ext _ _ fun j => isEmptyElim j)), degree_single g _⟩⟩
  hom_eq_zero hgh _ _ hX hY f := eq_zero_of_degree_of_ne hgh hX hY f
  exists_iso_biproduct X := by
    obtain ⟨Y, ⟨e⟩⟩ := exists_iso_biproduct_single X
    exact ⟨Finset.univ, fun i => single i.1 (Y i.1), fun i => degree_single i.1 _,
      ⟨e ≪≫ biproduct.whiskerEquiv (f := fun g => (single g (Y g) : GroupGradedObj G V))
        (g := fun i : (Finset.univ : Finset G) => (single i.1 (Y i.1) : GroupGradedObj G V))
        (Equiv.subtypeUnivEquiv Finset.mem_univ).symm fun _ => Iso.refl _⟩⟩
  tensor_mem hX hY := degree_tensor hX hY

end GroupGradedObj

end CategoryTheory

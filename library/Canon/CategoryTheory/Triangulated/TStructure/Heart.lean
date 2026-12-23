import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

namespace CategoryTheory.Triangulated.TStructure

open Limits Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)

/-- The Postnikov truncation `τ^{≤n} : C → C^{≤n}`: Mathlib's truncation `t.truncLE n`
corestricted to the full subcategory `C^{≤n}` of `C`. It is right adjoint to the inclusion
`C^{≤n} ⊂ C`, with counit `t.truncLEι n`. (The catalogue notion redirects to
ht-con-truncation-functors, whose source is listed.)
See more: gaitsgory-rozenblyum-vol1, §0.6.3, unnumbered.
Catalogue: rt-not-postnikov-truncation-functors. -/
noncomputable def truncLEFunctor (n : ℤ) : C ⥤ (t.le n).FullSubcategory :=
  (t.le n).lift (t.truncLE n) fun _ => t.le_of_isLE _ n

/-- The Postnikov truncation `τ^{≥n} : C → C^{≥n}`: Mathlib's truncation `t.truncGE n`
corestricted to the full subcategory `C^{≥n}` of `C`. It is left adjoint to the inclusion
`C^{≥n} ⊂ C`, with unit `t.truncGEπ n`. (The catalogue notion redirects to
ht-con-truncation-functors, whose source is listed.)
See more: gaitsgory-rozenblyum-vol1, §0.6.3, unnumbered.
Catalogue: rt-not-postnikov-truncation-functors. -/
noncomputable def truncGEFunctor (n : ℤ) : C ⥤ (t.ge n).FullSubcategory :=
  (t.ge n).lift (t.truncGE n) fun _ => t.ge_of_isGE _ n

/-- Followed by the inclusion `C^{≤n} ⊂ C`, the truncation `τ^{≤n} : C → C^{≤n}` is Mathlib's
truncation endofunctor `t.truncLE n`.
See more: gaitsgory-rozenblyum-vol1, §0.6.3, unnumbered.
Catalogue: rt-not-postnikov-truncation-functors. -/
@[simp]
lemma truncLEFunctor_comp_ι (n : ℤ) : t.truncLEFunctor n ⋙ (t.le n).ι = t.truncLE n :=
  rfl

/-- The underlying object of `τ^{≤n} X` is `(t.truncLE n).obj X`.
See more: gaitsgory-rozenblyum-vol1, §0.6.3, unnumbered.
Catalogue: rt-not-postnikov-truncation-functors. -/
@[simp]
lemma truncLEFunctor_obj_obj (n : ℤ) (X : C) :
    ((t.truncLEFunctor n).obj X).obj = (t.truncLE n).obj X :=
  rfl

/-- The underlying morphism of `τ^{≤n} f` is `(t.truncLE n).map f`.
See more: gaitsgory-rozenblyum-vol1, §0.6.3, unnumbered.
Catalogue: rt-not-postnikov-truncation-functors. -/
@[simp]
lemma truncLEFunctor_map_hom (n : ℤ) {X Y : C} (f : X ⟶ Y) :
    ((t.truncLEFunctor n).map f).hom = (t.truncLE n).map f :=
  rfl

/-- Followed by the inclusion `C^{≥n} ⊂ C`, the truncation `τ^{≥n} : C → C^{≥n}` is Mathlib's
truncation endofunctor `t.truncGE n`.
See more: gaitsgory-rozenblyum-vol1, §0.6.3, unnumbered.
Catalogue: rt-not-postnikov-truncation-functors. -/
@[simp]
lemma truncGEFunctor_comp_ι (n : ℤ) : t.truncGEFunctor n ⋙ (t.ge n).ι = t.truncGE n :=
  rfl

/-- The underlying object of `τ^{≥n} X` is `(t.truncGE n).obj X`.
See more: gaitsgory-rozenblyum-vol1, §0.6.3, unnumbered.
Catalogue: rt-not-postnikov-truncation-functors. -/
@[simp]
lemma truncGEFunctor_obj_obj (n : ℤ) (X : C) :
    ((t.truncGEFunctor n).obj X).obj = (t.truncGE n).obj X :=
  rfl

/-- The underlying morphism of `τ^{≥n} f` is `(t.truncGE n).map f`.
See more: gaitsgory-rozenblyum-vol1, §0.6.3, unnumbered.
Catalogue: rt-not-postnikov-truncation-functors. -/
@[simp]
lemma truncGEFunctor_map_hom (n : ℤ) {X Y : C} (f : X ⟶ Y) :
    ((t.truncGEFunctor n).map f).hom = (t.truncGE n).map f :=
  rfl

end CategoryTheory.Triangulated.TStructure

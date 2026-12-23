import Canon.CategoryTheory.Monoidal.Center.Unitary
import Canon.CategoryTheory.Bicategory.Linear.TwoVect
import Canon.CategoryTheory.Linear.CauchyCompletion
import Canon.CategoryTheory.Preadditive.Graded
import Mathlib.CategoryTheory.Idempotents.Biproducts
import Mathlib.CategoryTheory.Idempotents.FunctorExtension

noncomputable section

universe w v v' u u' u₃ u₄

namespace CategoryTheory

open Limits Idempotents
open scoped TensorProduct

section CauchyCompletion

variable (k : Type w) [CommRing k]

/-- The idempotent completion of a `k`-linear category is `k`-linear, on `f.f`. Scoped.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §2.2, after Proposition 2.11.
Catalogue: qt-con-cauchy-completion-of-a-linear-category. -/
scoped instance Idempotents.Karoubi.linear (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] : Linear k (Karoubi C) where
  homModule P Q :=
    letI : SMul k (P ⟶ Q) := ⟨fun r f => ⟨r • f.f, by rw [Linear.smul_comp, Linear.comp_smul,
      f.comm]⟩⟩
    Function.Injective.module k (Karoubi.inclusionHom P Q) (fun f g h => Karoubi.hom_ext _ _ h)
      fun _ _ => rfl
  smul_comp _ _ _ r f g := Karoubi.hom_ext _ _ (Linear.smul_comp _ _ _ r f.f g.f)
  comp_smul _ _ _ f r g := Karoubi.hom_ext _ _ (Linear.comp_smul _ _ _ f.f r g.f)

namespace cauchyCompletion

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]

open scoped Idempotents.Karoubi in
/-- `Ĉ` is `k`-linear.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §2.2, after Proposition 2.11.
Catalogue: qt-con-cauchy-completion-of-a-linear-category. -/
instance linear : Linear k (cauchyCompletion k C) :=
  inferInstanceAs (Linear k (Karoubi (Mat_ C)))

/-- `Ĉ` is Cauchy complete: finite biproducts and split idempotents.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §2.2, after Proposition 2.11.
Catalogue: qt-con-cauchy-completion-of-a-linear-category. -/
instance isCauchyComplete : IsCauchyComplete (cauchyCompletion k C) :=
  { toHasFiniteBiproducts := inferInstanceAs (HasFiniteBiproducts (Karoubi (Mat_ C)))
    toIsIdempotentComplete := inferInstanceAs (IsIdempotentComplete (Karoubi (Mat_ C))) }

/-- The inclusion `i` is `k`-linear.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §2.2, after Proposition 2.11.
Catalogue: qt-con-cauchy-completion-of-a-linear-category. -/
instance : (incl k C).Linear k where
  map_smul _ _ := rfl

variable {C} (D : Type u') [Category.{v'} D] [Preadditive D] [IsCauchyComplete D]

attribute [local simp] biproduct.lift_desc in
/-- The extension `Mat_ C ⥤ D` of an additive `F : C ⥤ D`: `M ↦ ⨁ᵢ F (M.X i)`, a matrix of
morphisms to the matrix of their images. Mathlib's `Mat_.lift` with `D` in any universes (that one
asks `D` to share the universes of `C`); equal to it by `rfl` where both are defined.
Auxiliary device, not printed on p. 11.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §2.2, after Proposition 2.11.
Catalogue: qt-con-cauchy-completion-of-a-linear-category. -/
@[simps]
def matLift (F : C ⥤ D) [F.Additive] : Mat_ C ⥤ D where
  obj M := ⨁ fun i => F.obj (M.X i)
  map f := biproduct.matrix fun i j => F.map (f i j)
  map_id M := by
    ext i j
    by_cases h : j = i
    · subst h; simp
    · simp [h]

/-- The extension `matLift F` is additive.
Auxiliary device, not printed on p. 11.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §2.2, after Proposition 2.11.
Catalogue: qt-con-cauchy-completion-of-a-linear-category. -/
instance matLift_additive (F : C ⥤ D) [F.Additive] : (matLift D F).Additive where
  map_add {X Y f g} := by
    refine biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => ?_
    change (biproduct.ι _ i ≫ biproduct.matrix (fun i j => F.map (f i j + g i j))) ≫
      biproduct.π _ j =
      (biproduct.ι _ i ≫ (biproduct.matrix (fun i j => F.map (f i j)) +
        biproduct.matrix (fun i j => F.map (g i j)))) ≫ biproduct.π _ j
    rw [Category.assoc, Category.assoc, Preadditive.add_comp, Preadditive.comp_add,
      biproduct.matrix_π, biproduct.ι_desc, biproduct.matrix_π, biproduct.ι_desc,
      biproduct.matrix_π, biproduct.ι_desc, F.map_add]

/-- The extension `matLift F` restricts to `F` along `Mat_.embedding`, by the one-summand
biproduct `⨁_{PUnit} F x ≅ F x`; modelled on Mathlib's `Mat_.embeddingLiftIso`.
This is an auxiliary construction that does not appear in the source (p. 11).
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §2.2, after Proposition 2.11.
Catalogue: qt-con-cauchy-completion-of-a-linear-category. -/
def matLiftEmbeddingIso (F : C ⥤ D) [F.Additive] : Mat_.embedding C ⋙ matLift D F ≅ F :=
  NatIso.ofComponents
    (fun X => show (⨁ fun _ : PUnit.{1} => F.obj X) ≅ F.obj X from
      { hom := biproduct.desc fun _ => 𝟙 (F.obj X)
        inv := biproduct.lift fun _ => 𝟙 (F.obj X)
        hom_inv_id := by
          refine biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => ?_
          cases i; cases j; simp
        inv_hom_id := by rw [biproduct.lift_desc]; simp })
    (fun {X Y} f => by
      change biproduct.matrix (fun _ _ => F.map f) ≫ biproduct.desc (fun _ => 𝟙 (F.obj Y)) =
        biproduct.desc (fun _ => 𝟙 (F.obj X)) ≫ F.map f
      refine biproduct.hom_ext' _ _ fun i => ?_
      cases i
      simp only [biproduct.matrix_desc]
      erw [biproduct.ι_desc, biproduct.ι_desc_assoc, Category.id_comp]
      simp)

/-- The extension `Ĉ ⥤ D` of an additive `F : C ⥤ D` into a Cauchy complete `D`. The target `D`
lies in any universes `u'`, `v'`, not only in those of `C`. Built from `matLift`, the
universe-general copy of `Mat_.lift`.
p. 11 prints ⸢any functor⸣; here F is additive, and linearity is not asked.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §2.2, after Proposition 2.11.
Catalogue: qt-con-cauchy-completion-of-a-linear-category. -/
def lift (F : C ⥤ D) [F.Additive] : cauchyCompletion k C ⥤ D :=
  (functorExtension (Mat_ C) D).obj (matLift D F)

/-- The extension restricts to `F` along the inclusion: `i ⋙ lift F ≅ F`. On an object it is the
retraction of the splitting chosen by `lift`, followed by the projection of a biproduct with one
summand onto that summand. Together with `lift F` it determines any other additive extension up to
a unique isomorphism.

See more: bdsv-modular-categories-bordism p.11
See more: bdsv-modular-categories-bordism p.11 -/
def liftIso (F : C ⥤ D) [F.Additive] : incl k C ⋙ lift k D F ≅ F :=
  Functor.isoWhiskerLeft (Mat_.embedding C)
      (Functor.isoWhiskerRight ((functorExtension₂CompWhiskeringLeftToKaroubiIso (Mat_ C) D).app
          (matLift D F)) (toKaroubiEquivalence D).inverse ≪≫
        Functor.isoWhiskerLeft (matLift D F) (toKaroubiEquivalence D).unitIso.symm ≪≫
          Functor.rightUnitor _) ≪≫
    matLiftEmbeddingIso D F

/-- The extension to `Ĉ` of `θ : 𝟭 C ⟶ 𝟭 C`: diagonal in `Mat_ C`, `p ≫ θ_x` on `(x, p)`.
Auxiliary device, not printed on p. 11: an extension of θ to Ĉ.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §2.2, after Proposition 2.11.
Catalogue: qt-con-cauchy-completion-of-a-linear-category. -/
def centralExt (θ : 𝟭 C ⟶ 𝟭 C) : 𝟭 (cauchyCompletion k C) ⟶ 𝟭 (cauchyCompletion k C) :=
  (functorExtension₂ (Mat_ C) (Mat_ C)).map (X := 𝟭 _) (Y := 𝟭 _)
    { app M := fun i j => (𝟙 M : M ⟶ M) i j ≫ θ.app (M.X j)
      naturality M N f := by
        ext i j
        erw [Mat_.comp_apply, Mat_.comp_apply, Finset.sum_eq_single j, Finset.sum_eq_single i]
        · simpa only [Functor.id_obj, Functor.id_map, Mat_.id_apply_self, Category.id_comp] using
            θ.naturality (f i j)
        · intro b _ hb
          erw [Mat_.id_apply_of_ne _ _ _ (Ne.symm hb)]
          simp only [zero_comp]
        · simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]
        · intro b _ hb
          erw [Mat_.id_apply_of_ne _ _ _ hb]
          simp only [zero_comp, comp_zero]
        · simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff] }

end cauchyCompletion

end CauchyCompletion

variable (k : Type w) [Field k]

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  (D : Type u') [Category.{v'} D] [Preadditive D] [Linear k D]

/-- `C ⊗̂ D`: the Cauchy completion of `C ⊠ D`, whose objects are pairs and whose spaces of
morphisms are `Hom_C ⊗_k Hom_D`, composed factor by factor. It is an object of `2Vect_k`.

Convention: `C` and `D` may be any `k`-linear categories; they need not be Cauchy complete.

See more: bdsv-modular-categories-bordism p.10
See more: bdsv-modular-categories-bordism p.9
See more: bdsv-modular-categories-bordism p.11
See more: bdsv-modular-categories-bordism p.10 -/
def cauchyTensor : CauchyCompleteLinCat.{w, max v v', max 1 u u' v v'} k :=
  { carrier := cauchyCompletion k (LinearTensor k C D) }

namespace cauchyTensor

variable {C D}

/-- The pure object `c ⊠ d` of `C ⊗̂ D`: `pure c d` is i(c,d), the pair `(c, d)` under the
canonical inclusion `incl` into the Cauchy completion of `C ⊠ D`.
See more: BDSV, Definition 2.5 (p. 9); §2.2, after Proposition 2.11 (p. 11)
Catalogue: qt-con-completed-tensor-product-in-2vect. -/
def pure (c : C) (d : D) : (cauchyTensor k C D).carrier :=
  (cauchyCompletion.incl k (LinearTensor k C D)).obj ⟨c, d⟩

end cauchyTensor

/-- Definition 2.7 does not print the unit; this is the Cauchy completion of k as a one-object
category.
See more: BDSV, §2.2, after Proposition 2.11, and Example 2.12 (p. 11)
Catalogue: qt-con-completed-tensor-product-in-2vect. -/
def unitCategory : CauchyCompleteLinCat.{w, w, max 1 w} k :=
  { carrier := cauchyCompletion k (SingleObj k) }

end CategoryTheory

import Canon.AlgebraicTopology.TQFT.OpenClosed.Maximal
import Canon.CategoryTheory.Linear.CauchyCompletion.Sanity
import Canon.CategoryTheory.Linear.CauchyTensor
import Canon.CategoryTheory.Preadditive.Graded
import Canon.Lemmas.CategoryTheory.AdditiveDense
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section

universe u v u' v'

open CategoryTheory Idempotents
open scoped TensorProduct

namespace CategoryTheory.CauchyTensorSanity

open CauchyCompletionSanity

variable (k : Type) [Field k]

/-- In `Mat_ C`, on a one-entry object, `(𝟙 ≫ (𝟙ᵢⱼ ≫ t)ᵢⱼ)₍₎₍₎ = t`. -/
theorem embedding_diag_apply {C : Type u} [Category.{v} C] [Preadditive C] (X : C) (t : X ⟶ X) :
    (𝟙 ((Mat_.embedding C).obj X) ≫ (fun i j => (𝟙 ((Mat_.embedding C).obj X) :
      (Mat_.embedding C).obj X ⟶ (Mat_.embedding C).obj X) i j ≫ t :
      (Mat_.embedding C).obj X ⟶ (Mat_.embedding C).obj X)) PUnit.unit PUnit.unit = t :=
  (congrFun (congrFun (Category.id_comp _) PUnit.unit) PUnit.unit).trans
    ((congrArg (· ≫ t) (Mat_.id_apply_self ((Mat_.embedding C).obj X) PUnit.unit)).trans
      (Category.id_comp t))

/-- The inclusion `i : C ⥤ Ĉ` as a `k`-linear bijection on hom spaces. -/
def inclHomEquiv (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] (X Y : C) :
    (X ⟶ Y) ≃ₗ[k] ((cauchyCompletion.incl k C).obj X ⟶ (cauchyCompletion.incl k C).obj Y) :=
  LinearEquiv.ofBijective ((cauchyCompletion.incl k C).mapLinearMap k)
    ⟨fun f g h => congrArg (fun (φ : (cauchyCompletion.incl k C).obj X ⟶
        (cauchyCompletion.incl k C).obj Y) => φ.f PUnit.unit PUnit.unit) h,
     fun g => ⟨g.f PUnit.unit PUnit.unit,
       Karoubi.hom_ext _ _ (Mat_.hom_ext _ _ fun i j => by cases i; cases j; rfl)⟩⟩

/-- Every endomorphism of `splitImage` has second coordinate `0`. -/
theorem splitImage_snd (φ : splitImage k ⟶ splitImage k) :
    (φ.f PUnit.unit PUnit.unit : k × k).2 = 0 := by
  have hφ : φ.f = (Mat_.embedding (SingleObj (k × k))).map (φ.f PUnit.unit PUnit.unit) :=
    Mat_.hom_ext _ _ fun i j => by cases i; cases j; rfl
  have h := φ.comm
  rw [hφ] at h
  have h' : idemFst k ≫ φ.f PUnit.unit PUnit.unit ≫ idemFst k = φ.f PUnit.unit PUnit.unit :=
    (Mat_.embedding (SingleObj (k × k))).map_injective (by
      rw [Functor.map_comp, Functor.map_comp]; exact h)
  rw [← h']
  change (0 : k) * (φ.f PUnit.unit PUnit.unit : k × k).2 * 0 = 0
  simp

/-- `End(splitImage) ≃ₗ[k] k`, by the first coordinate. -/
def splitImageEndEquiv : (splitImage k ⟶ splitImage k) ≃ₗ[k] k where
  toFun φ := (φ.f PUnit.unit PUnit.unit : k × k).1
  invFun c := ⟨(Mat_.embedding (SingleObj (k × k))).map (((c, 0) : k × k)), by
    change (Mat_.embedding (SingleObj (k × k))).map (idemFst k) ≫
      (Mat_.embedding (SingleObj (k × k))).map (((c, 0) : k × k)) ≫
        (Mat_.embedding (SingleObj (k × k))).map (idemFst k) = _
    rw [← Functor.map_comp, ← Functor.map_comp]; congr 1
    change (((1 : k), (0 : k)) * ((c, 0) : k × k)) * ((1 : k), (0 : k)) = ((c, 0) : k × k)
    simp⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv φ := Karoubi.hom_ext _ _ (Mat_.hom_ext _ _ fun i j => by
    cases i; cases j; exact Prod.ext rfl (splitImage_snd k φ).symm)
  right_inv _ := rfl

/-- The completion of `SingleObj k`, whose objects are finite-dimensional spaces up to splitting. -/
abbrev Vk : Type 1 := cauchyCompletion k (SingleObj k)

/-- The object `i ⋆` of `Vk`. -/
def starK : Vk k := (cauchyCompletion.incl k (SingleObj k)).obj (SingleObj.star k)

/-- In the unit `Vect_k`, `End(i ⋆) = k` has dimension `1`. -/
theorem unitCategory_finrank_end :
    Module.finrank k (((cauchyCompletion.incl k (SingleObj k)).obj (SingleObj.star k) :
        (unitCategory k).carrier) ⟶ (cauchyCompletion.incl k (SingleObj k)).obj
          (SingleObj.star k)) = 1 :=
  (inclHomEquiv k (SingleObj k) (SingleObj.star k) (SingleObj.star k)).finrank_eq.symm.trans
    (Module.finrank_self k)

/-- In `Ĉ` for `C = SingleObj (k × k)`, `End(i X) = k × k` has dimension `2`. -/
theorem finrank_end_incl_prod (X : SingleObj (k × k)) :
    Module.finrank k ((cauchyCompletion.incl k (SingleObj (k × k))).obj X ⟶
      (cauchyCompletion.incl k (SingleObj (k × k))).obj X) = 2 :=
  (inclHomEquiv k (SingleObj (k × k)) X X).finrank_eq.symm.trans (by
    change Module.finrank k (k × k) = 2
    rw [Module.finrank_prod, Module.finrank_self])

/-- The idempotent `(1, 0)` of `SingleObj (k × k)` splits in `Ĉ`, with image `End = k`. -/
theorem finrank_end_splitImage : Module.finrank k (splitImage k ⟶ splitImage k) = 1 :=
  (splitImageEndEquiv k).finrank_eq.trans (Module.finrank_self k)

/-- Non-instance: no object of `SingleObj (k × k)` becomes the image of `(1, 0)` in `Ĉ`. -/
theorem splitImage_not_incl (X : SingleObj (k × k)) :
    Module.finrank k ((cauchyCompletion.incl k (SingleObj (k × k))).obj X ⟶
      (cauchyCompletion.incl k (SingleObj (k × k))).obj X) ≠
      Module.finrank k (splitImage k ⟶ splitImage k) := by
  rw [finrank_end_incl_prod, finrank_end_splitImage]; decide

/-- Agreement: the scoped `Karoubi.linear` is OpenClosed.Maximal's scoped `Karoubi.instLinear`. -/
theorem karoubi_linear_eq_instLinear (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] : Karoubi.linear k C = Karoubi.instLinear k :=
  rfl

/-- Test (`⊗` against `×`): for `A = Fin 3 → k`, `End(⋆ ⊠ ⋆) = A ⊗ A` has dimension `9`. -/
theorem finrank_end_pure :
    Module.finrank k (cauchyTensor.pure k (SingleObj.star (Fin 3 → k))
        (SingleObj.star (Fin 3 → k)) ⟶ cauchyTensor.pure k (SingleObj.star (Fin 3 → k))
          (SingleObj.star (Fin 3 → k))) = 9 :=
  (inclHomEquiv k (LinearTensor k (SingleObj (Fin 3 → k)) (SingleObj (Fin 3 → k)))
    ⟨SingleObj.star _, SingleObj.star _⟩ ⟨SingleObj.star _, SingleObj.star _⟩
    ).finrank_eq.symm.trans (by
      change Module.finrank k ((Fin 3 → k) ⊗[k] (Fin 3 → k)) = 9
      rw [Module.finrank_tensorProduct, Module.finrank_fin_fun])

/-- Characterisation: `centralExt θ` is `θ_x` on `i x`. -/
theorem centralExt_app_incl {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    (θ : 𝟭 C ⟶ 𝟭 C) (X : C) :
    (cauchyCompletion.centralExt k θ).app ((cauchyCompletion.incl k C).obj X) =
      (cauchyCompletion.incl k C).map (θ.app X) := by
  apply Karoubi.hom_ext
  apply Mat_.hom_ext
  rintro ⟨⟩ ⟨⟩
  exact embedding_diag_apply X (θ.app X)

/-- `lift 𝟭 : Vk̂ ⥤ Vk` keeps `End(i ⋆) = k`, through `liftIso`. -/
theorem lift_finrank_end :
    Module.finrank k ((cauchyCompletion.lift k (Vk k) (𝟭 (Vk k))).obj
        ((cauchyCompletion.incl k (Vk k)).obj (starK k)) ⟶
      (cauchyCompletion.lift k (Vk k) (𝟭 (Vk k))).obj
        ((cauchyCompletion.incl k (Vk k)).obj (starK k))) = 1 :=
  (Linear.homCongr k ((cauchyCompletion.liftIso k (Vk k) (𝟭 (Vk k))).app (starK k))
    ((cauchyCompletion.liftIso k (Vk k) (𝟭 (Vk k))).app (starK k))).finrank_eq.trans
    ((inclHomEquiv k (SingleObj k) (SingleObj.star k) (SingleObj.star k)).finrank_eq.symm.trans
      (Module.finrank_self k))

/-- Value: the extension of the identity functor of the completion of `SingleObj ℚ` takes the
one-term tuple `(i ⋆)` to an object with a one-dimensional algebra of endomorphisms. -/
theorem finrank_end_lift_id :
    Module.finrank ℚ
      ((cauchyCompletion.lift ℚ (cauchyCompletion ℚ (SingleObj ℚ)) (𝟭 _)).obj
          ((cauchyCompletion.incl ℚ (cauchyCompletion ℚ (SingleObj ℚ))).obj
            ((cauchyCompletion.incl ℚ (SingleObj ℚ)).obj (SingleObj.star ℚ))) ⟶
        (cauchyCompletion.lift ℚ (cauchyCompletion ℚ (SingleObj ℚ)) (𝟭 _)).obj
          ((cauchyCompletion.incl ℚ (cauchyCompletion ℚ (SingleObj ℚ))).obj
            ((cauchyCompletion.incl ℚ (SingleObj ℚ)).obj (SingleObj.star ℚ)))) = 1 :=
  lift_finrank_end ℚ

/-- Characterisation on a test object: for `θ = 0` on `SingleObj ℚ`, `centralExt θ` is `0` on
`i ⋆`; a `centralExt` that ignores `θ` (the identity) gives `𝟙 ≠ 0` there. -/
theorem centralExt_zero_app_star :
    (cauchyCompletion.centralExt ℚ (0 : 𝟭 (SingleObj ℚ) ⟶ 𝟭 (SingleObj ℚ))).app
      ((cauchyCompletion.incl ℚ (SingleObj ℚ)).obj (SingleObj.star ℚ)) = 0 := by
  rw [centralExt_app_incl, NatTrans.app_zero, Functor.map_zero]

/-- Characterisation: the unit `Vect_ℚ` is completed from a category with `End = ℚ`, of
dimension `1`, at every entry of every object; a completion of `SingleObj (ℚ × ℚ)` gives `2`. -/
theorem unitCategory_finrank_entry_end :
    ∀ (X : (unitCategory ℚ).carrier) (i : X.X.ι),
      Module.finrank ℚ (X.X.X i ⟶ X.X.X i) = 1 :=
  fun _ _ => Module.finrank_self ℚ

/-- The completion of `SingleObj (k × k)`, one universe above `SingleObj (k × k)`. -/
abbrev VkProd : Type 1 := cauchyCompletion k (SingleObj (k × k))

/-- Separating example: `lift` accepts a target one universe above the source.
For `C = SingleObj k` (in `Type`) and
`D = Vk k` (in `Type 1`), `lift (incl)` keeps `End(i ⋆) = k`, of dimension `1`; a `lift` whose
target must share the universes of `C` does not accept this `D`.
Catalogue: qt-con-cauchy-completion-of-a-linear-category. -/
theorem lift_incl_finrank_end :
    Module.finrank k ((cauchyCompletion.lift k (Vk k) (cauchyCompletion.incl k (SingleObj k))).obj
        ((cauchyCompletion.incl k (SingleObj k)).obj (SingleObj.star k)) ⟶
      (cauchyCompletion.lift k (Vk k) (cauchyCompletion.incl k (SingleObj k))).obj
        ((cauchyCompletion.incl k (SingleObj k)).obj (SingleObj.star k))) = 1 :=
  (Linear.homCongr k
    ((cauchyCompletion.liftIso k (Vk k) (cauchyCompletion.incl k (SingleObj k))).app
      (SingleObj.star k))
    ((cauchyCompletion.liftIso k (Vk k) (cauchyCompletion.incl k (SingleObj k))).app
      (SingleObj.star k))).finrank_eq.trans (unitCategory_finrank_end k)

/-- Sound and non-degenerate: for `C = SingleObj (k × k)` and `D = VkProd k` (one universe up),
`lift (incl)` sends `i ⋆` to an object with `End = k × k`, of dimension `2` (neither `0` nor
`1`). -/
theorem lift_incl_prod_finrank_end :
    Module.finrank k
      ((cauchyCompletion.lift k (VkProd k) (cauchyCompletion.incl k (SingleObj (k × k)))).obj
        ((cauchyCompletion.incl k (SingleObj (k × k))).obj (SingleObj.star (k × k))) ⟶
      (cauchyCompletion.lift k (VkProd k) (cauchyCompletion.incl k (SingleObj (k × k)))).obj
        ((cauchyCompletion.incl k (SingleObj (k × k))).obj (SingleObj.star (k × k)))) = 2 :=
  (Linear.homCongr k
    ((cauchyCompletion.liftIso k (VkProd k) (cauchyCompletion.incl k (SingleObj (k × k)))).app
      (SingleObj.star (k × k)))
    ((cauchyCompletion.liftIso k (VkProd k) (cauchyCompletion.incl k (SingleObj (k × k)))).app
      (SingleObj.star (k × k)))).finrank_eq.trans
    (finrank_end_incl_prod k (SingleObj.star (k × k)))

/-- Agreement: where `D` shares the universes of `C`, the universe-general `matLift` is Mathlib's
`Mat_.lift`, by `rfl`; so `lift` there is the `functorExtension` of `Mat_.lift`. -/
theorem matLift_eq_mat_lift {C : Type u} [Category.{v} C] [Preadditive C]
    {D : Type u} [Category.{v} D] [Preadditive D] [IsCauchyComplete D] (F : C ⥤ D)
    [F.Additive] : cauchyCompletion.matLift D F = Mat_.lift F :=
  rfl

/-- Agreement: where `D` shares the universes of `C`, `lift F` is the `functorExtension` of
Mathlib's `Mat_.lift F`, by `rfl`. -/
theorem lift_eq_functorExtension_mat_lift {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] {D : Type u} [Category.{v} D] [Preadditive D] [IsCauchyComplete D]
    (F : C ⥤ D) [F.Additive] :
    cauchyCompletion.lift k D F = (functorExtension (Mat_ C) D).obj (Mat_.lift F) :=
  rfl

end CategoryTheory.CauchyTensorSanity

namespace CategoryTheory.CauchyLiftSanity

universe w

open Limits CauchyCompletionSanity

variable (k : Type w) [CommRing k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]

variable {C}

variable (D : Type u') [Category.{v'} D] [Preadditive D] [IsCauchyComplete D]

/-- The extension of an additive functor to the idempotent completions is additive. -/
instance functorExtension₂_obj_additive {A : Type*} [Category A] [Preadditive A]
    {B : Type*} [Category B] [Preadditive B] (G : A ⥤ B) [G.Additive] :
    ((functorExtension₂ A B).obj G).Additive where
  map_add {_ _ f g} := Karoubi.hom_ext _ _ (G.map_add (f := f.f) (g := g.f))

/-- Property: the extension `lift F` is additive. -/
instance lift_additive (F : C ⥤ D) [F.Additive] : (cauchyCompletion.lift k D F).Additive :=
  inferInstanceAs ((functorExtension₂ (Mat_ C) D).obj (cauchyCompletion.matLift D F) ⋙
    (toKaroubiEquivalence D).inverse).Additive

/-- The universal property of the pair `(lift F, liftIso F)`: every additive `G : Ĉ ⥤ D` with an
isomorphism `α : i ⋙ G ≅ F` is isomorphic to `lift F`, by exactly one isomorphism that
restricts along `i` to `α` followed by the inverse of `liftIso F`. So `lift F` is the only additive
extension of `F` up to isomorphism, whatever biproducts and splittings are chosen in `D`, and
`liftIso F` is determined up to that unique isomorphism. -/
theorem existsUnique_iso_lift (F : C ⥤ D) [F.Additive] (G : cauchyCompletion k C ⥤ D)
    [G.Additive] (α : cauchyCompletion.incl k C ⋙ G ≅ F) :
    ∃! β : G ≅ cauchyCompletion.lift k D F,
      Functor.whiskerLeft (cauchyCompletion.incl k C) β.hom ≫
        (cauchyCompletion.liftIso k D F).hom = α.hom := by
  obtain ⟨β, hβ, huniq⟩ := Functor.existsUnique_iso_whiskerLeft_eq (cauchyCompletion.incl k C)
    (exists_sum_comp_eq_id k) (α ≪≫ (cauchyCompletion.liftIso k D F).symm)
  refine ⟨β, ?_, fun β' hβ' => huniq β' ?_⟩
  · change _ = α.hom ≫ (cauchyCompletion.liftIso k D F).inv at hβ
    rw [hβ, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · change _ = α.hom ≫ (cauchyCompletion.liftIso k D F).inv
    rw [← hβ', Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Transformations extend as well: every `α : F ⟶ G` comes from exactly one transformation between
the extensions, read through `liftIso F` and `liftIso G`. So `(lift, liftIso)` is inverse to the
restriction along `i` on functors and on transformations. -/
theorem existsUnique_natTrans_lift {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G) :
    ∃! β : cauchyCompletion.lift k D F ⟶ cauchyCompletion.lift k D G,
      Functor.whiskerLeft (cauchyCompletion.incl k C) β ≫ (cauchyCompletion.liftIso k D G).hom =
        (cauchyCompletion.liftIso k D F).hom ≫ α := by
  obtain ⟨β, hβ⟩ := Functor.exists_natTrans_whiskerLeft_eq (cauchyCompletion.incl k C)
    (exists_sum_comp_eq_id k)
    ((cauchyCompletion.liftIso k D F).hom ≫ α ≫ (cauchyCompletion.liftIso k D G).inv)
  refine ⟨β, by simp [hβ], fun β' hβ' => Functor.natTrans_ext_of_sum_comp_eq_id
    (cauchyCompletion.incl k C) (exists_sum_comp_eq_id k) fun X => ?_⟩
  refine congrArg (fun t => t.app X) (?_ : Functor.whiskerLeft (cauchyCompletion.incl k C) β' =
    Functor.whiskerLeft (cauchyCompletion.incl k C) β)
  rw [hβ, ← Category.assoc, Iso.eq_comp_inv]
  exact hβ'

/-- Property: the extension of a `k`-linear functor into a `k`-linear Cauchy complete category is
`k`-linear, which is the extension that p. 11 prints. -/
theorem lift_map_smul [Linear k D] (F : C ⥤ D) [F.Additive] [F.Linear k]
    {P Q : cauchyCompletion k C} (f : P ⟶ Q) (r : k) :
    (cauchyCompletion.lift k D F).map (r • f) = r • (cauchyCompletion.lift k D F).map f := by
  refine Functor.map_smul_of_sum_comp_eq_id (cauchyCompletion.incl k C) (exists_sum_comp_eq_id k)
    (fun r X => ?_) f r
  have h := (cauchyCompletion.liftIso k D F).hom.naturality (r • 𝟙 X)
  rw [Functor.comp_map, F.map_smul, F.map_id, Linear.comp_smul, Category.comp_id,
    (cauchyCompletion.incl k C).map_smul, (cauchyCompletion.incl k C).map_id] at h
  rw [← cancel_mono ((cauchyCompletion.liftIso k D F).hom.app X), h, Linear.smul_comp,
    Category.id_comp]

/-- Value: the extension of the inclusion `i : C ⥤ Ĉ` is the identity functor of `Ĉ`. -/
theorem nonempty_id_iso_lift_incl :
    Nonempty (𝟭 (cauchyCompletion k C) ≅
      cauchyCompletion.lift k (cauchyCompletion k C) (cauchyCompletion.incl k C)) :=
  ⟨(existsUnique_iso_lift k (cauchyCompletion k C) (cauchyCompletion.incl k C)
    (𝟭 (cauchyCompletion k C)) (Functor.rightUnitor _)).exists.choose⟩

section Field

open CauchyTensorSanity

variable (K : Type) [Field K]

/-- Value on an object that is not of the form `i x`: for `C = SingleObj (K × K)`, the extension
of the inclusion sends the image of the idempotent `(1, 0)` to an object with `End = K`, of
dimension `1`; an extension that forgets the idempotent gives `End = K × K`, of dimension `2`. -/
theorem finrank_end_lift_incl_splitImage :
    Module.finrank K
      ((cauchyCompletion.lift K (VkProd K) (cauchyCompletion.incl K (SingleObj (K × K)))).obj
          (splitImage K) ⟶
        (cauchyCompletion.lift K (VkProd K) (cauchyCompletion.incl K (SingleObj (K × K)))).obj
          (splitImage K)) = 1 := by
  obtain ⟨e⟩ := nonempty_id_iso_lift_incl K (C := SingleObj (K × K))
  exact (Linear.homCongr K (e.app (splitImage K)) (e.app (splitImage K))).finrank_eq.symm.trans
    (finrank_end_splitImage K)

/-- Non-example: the extension of the inclusion does not send the image of `(1, 0)` to `i ⋆`; it
keeps the idempotent. -/
theorem not_nonempty_lift_incl_splitImage_iso_incl :
    ¬ Nonempty
      ((cauchyCompletion.lift K (VkProd K) (cauchyCompletion.incl K (SingleObj (K × K)))).obj
          (splitImage K) ≅
        (cauchyCompletion.incl K (SingleObj (K × K))).obj (SingleObj.star (K × K))) := by
  rintro ⟨e⟩
  have h := (Linear.homCongr K e e).finrank_eq
  rw [finrank_end_lift_incl_splitImage, finrank_end_incl_prod] at h
  exact absurd h (by decide)


/-- Property of the unit: every natural endomorphism of the identity functor of the unit
category is multiplication by one scalar, as for `Vect_K`; in the completion of
`SingleObj (K × K)` the pair `(1, 0)` gives one that is not. -/
theorem unitCategory_natTrans_id_eq_smul
    (θ : 𝟭 (unitCategory K).carrier ⟶ 𝟭 (unitCategory K).carrier) :
    ∃ r : K, ∀ X : (unitCategory K).carrier, θ.app X = r • 𝟙 X := by
  let θ' : 𝟭 (cauchyCompletion K (SingleObj K)) ⟶ 𝟭 (cauchyCompletion K (SingleObj K)) := θ
  let r : K := (θ'.app ((cauchyCompletion.incl K (SingleObj K)).obj (SingleObj.star K))).f
    PUnit.unit PUnit.unit
  let ρ : 𝟭 (cauchyCompletion K (SingleObj K)) ⟶ 𝟭 (cauchyCompletion K (SingleObj K)) :=
    { app := fun X => r • 𝟙 X
      naturality := fun X Y f => by
        change f ≫ (r • 𝟙 Y) = (r • 𝟙 X) ≫ f
        rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp] }
  have h : θ' = ρ := Functor.natTrans_ext_of_sum_comp_eq_id (cauchyCompletion.incl K (SingleObj K))
    (exists_sum_comp_eq_id K) (fun X => by
      apply Karoubi.hom_ext
      apply Mat_.hom_ext
      rintro ⟨⟩ ⟨⟩
      change r = r • (𝟙 ((Mat_.embedding (SingleObj K)).obj X) :
        (Mat_.embedding (SingleObj K)).obj X ⟶ (Mat_.embedding (SingleObj K)).obj X)
          PUnit.unit PUnit.unit
      exact ((congrArg (r • ·) (Mat_.id_apply_self ((Mat_.embedding (SingleObj K)).obj X)
        PUnit.unit)).trans (mul_one r)).symm)
  exact ⟨r, fun X => congrArg (fun t => t.app X) h⟩

end Field

end CategoryTheory.CauchyLiftSanity

/-! ### Laws of `⊗̂`: symmetry, unit, morphisms between pure objects, and `liftIso` -/

section LawTests

universe w

namespace CategoryTheory.CauchyTensorLawSanity

open Idempotents Limits

section Equivalences

variable {A : Type*} [Category.{v} A] [Preadditive A] {B : Type*} [Category.{v} B] [Preadditive B]

/-- Entrywise application of an additive equivalence is an equivalence of matrix categories. -/
theorem mapMat_isEquivalence (F : A ⥤ B) [F.Additive] [F.IsEquivalence] :
    F.mapMat_.IsEquivalence := by
  have : F.mapMat_.Faithful := ⟨fun h => Mat_.hom_ext _ _ fun i j =>
    F.map_injective (congrFun (congrFun h i) j)⟩
  have : F.mapMat_.Full := ⟨fun g => ⟨fun i j => F.preimage (g i j),
    Mat_.hom_ext _ _ fun i j => F.map_preimage (g i j)⟩⟩
  have : F.mapMat_.EssSurj := ⟨fun N =>
    ⟨⟨N.ι, fun i => F.objPreimage (N.X i)⟩, ⟨Mat_.isoBiproductEmbedding _ ≪≫
      biproduct.mapIso (fun i => (Mat_.embedding B).mapIso (F.objObjPreimageIso (N.X i))) ≪≫
        (Mat_.isoBiproductEmbedding N).symm⟩⟩⟩
  exact { }

/-- The extension of an equivalence to the idempotent completions is an equivalence. -/
theorem functorExtension₂_isEquivalence {A : Type*} [Category A] {B : Type*} [Category B]
    (F : A ⥤ B) [F.IsEquivalence] : ((functorExtension₂ A B).obj F).IsEquivalence := by
  have : ((functorExtension₂ A B).obj F).Faithful :=
    ⟨fun h => Karoubi.hom_ext _ _ (F.map_injective (congrArg Karoubi.Hom.f h))⟩
  have : ((functorExtension₂ A B).obj F).Full := ⟨fun {P Q} g => by
    let f : F.obj P.X ⟶ F.obj Q.X := g.f
    have hf : F.map P.p ≫ f ≫ F.map Q.p = f := g.comm
    refine ⟨⟨F.preimage f, F.map_injective ?_⟩, Karoubi.hom_ext _ _ (F.map_preimage f)⟩
    simpa using hf⟩
  have : ((functorExtension₂ A B).obj F).EssSurj := ⟨fun Q => by
    let φ := F.objObjPreimageIso Q.X
    let q : F.obj (F.objPreimage Q.X) ⟶ F.obj (F.objPreimage Q.X) := φ.hom ≫ Q.p ≫ φ.inv
    have hq : q ≫ q = q := by simp [q]
    have hp : F.preimage q ≫ F.preimage q = F.preimage q := F.map_injective (by simp [hq])
    let R : Karoubi B := ⟨_, q, hq⟩
    let e : R ≅ Q :=
      { hom := ⟨φ.hom ≫ Q.p, by simp [R, q]⟩
        inv := ⟨Q.p ≫ φ.inv, by simp [R, q]⟩
        hom_inv_id := Karoubi.hom_ext _ _ (by simp [R, q])
        inv_hom_id := Karoubi.hom_ext _ _ (by simp) }
    refine ⟨⟨_, F.preimage q, hp⟩, ⟨eqToIso (X := ((functorExtension₂ A B).obj F).obj ⟨_, F.preimage q, hp⟩) (Y := R)
      (Karoubi.ext rfl ?_) ≪≫ e⟩⟩
    erw [eqToHom_refl, Category.comp_id, Category.id_comp]
    exact F.map_preimage q⟩
  exact { }

end Equivalences

variable (k : Type w) [Field k]

section Symmetry

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  (D : Type u') [Category.{v} D] [Preadditive D] [Linear k D]

/-- The exchange of the two factors of `C ⊠ D`. -/
def swap : LinearTensor k C D ⥤ LinearTensor k D C where
  obj p := ⟨p.snd, p.fst⟩
  map φ := TensorProduct.comm k _ _ φ
  map_id p := TensorProduct.comm_tmul k _ _ (𝟙 p.fst) (𝟙 p.snd)
  map_comp {p q r} φ ψ := by
    change TensorProduct.comm k _ _ (LinearTensor.compₗ p q r φ ψ) =
      LinearTensor.compₗ (K := D) (L := C) ⟨p.snd, p.fst⟩ ⟨q.snd, q.fst⟩ ⟨r.snd, r.fst⟩
        (TensorProduct.comm k _ _ φ) (TensorProduct.comm k _ _ ψ)
    induction φ using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul a b =>
      induction ψ using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul c d => simp [LinearTensor.compₗ]

instance : (swap k C D).Additive where
  map_add {_ _ x y} := (TensorProduct.comm k _ _).map_add x y

/-- The exchange is an equivalence. -/
theorem swap_isEquivalence : (swap k C D).IsEquivalence := by
  have : (swap k C D).Faithful := ⟨fun h => (TensorProduct.comm k _ _).injective h⟩
  have : (swap k C D).Full := ⟨fun g => (TensorProduct.comm k _ _).surjective g⟩
  have : (swap k C D).EssSurj := ⟨fun p => ⟨⟨p.snd, p.fst⟩, ⟨Iso.refl _⟩⟩⟩
  exact { }

/-- Property: `⊗̂` is symmetric. There is an equivalence `C ⊗̂ D ≌ D ⊗̂ C` that takes each pure
object `c ⊠ d` to `d ⊠ c`, as required of the product of a symmetric monoidal 2-category. -/
theorem exists_equivalence_comm :
    ∃ e : (cauchyTensor k C D).carrier ≌ (cauchyTensor k D C).carrier, ∀ c d,
      Nonempty (e.functor.obj (cauchyTensor.pure k c d) ≅ cauchyTensor.pure k d c) := by
  let G : (cauchyTensor k C D).carrier ⥤ (cauchyTensor k D C).carrier :=
    (functorExtension₂ _ _).obj (swap k C D).mapMat_
  have := swap_isEquivalence k C D
  have := mapMat_isEquivalence (swap k C D)
  have : G.IsEquivalence := functorExtension₂_isEquivalence (swap k C D).mapMat_
  refine ⟨G.asEquivalence, fun c d => ⟨eqToIso (Karoubi.ext rfl ?_)⟩⟩
  erw [eqToHom_refl, Category.comp_id, Category.id_comp]
  exact (swap k C D).mapMat_.map_id _

end Symmetry

section Unit

variable (C : Type u) [Category.{w} C] [Preadditive C] [Linear k C]

/-- The action of `k` on `C`: the pair `(⋆, x)` goes to `x` and `r ⊗ f` to `r • f`. -/
def unitAction : LinearTensor k (SingleObj k) C ⥤ C where
  obj p := p.snd
  map φ := TensorProduct.lid k _ φ
  map_id p := (TensorProduct.lid_tmul (R := k) (𝟙 p.snd) (1 : k)).trans (one_smul k _)
  map_comp {p q r} φ ψ := by
    change TensorProduct.lid k _ (LinearTensor.compₗ p q r φ ψ) =
      TensorProduct.lid k _ φ ≫ TensorProduct.lid k _ ψ
    induction φ using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply, zero_comp]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, Preadditive.add_comp]
    | tmul a b =>
      induction ψ using TensorProduct.induction_on with
      | zero => simp only [map_zero, comp_zero]
      | add x y hx hy => simp only [map_add, hx, hy, Preadditive.comp_add]
      | tmul c d =>
        change TensorProduct.lid k _ (((c : k) * a : k) ⊗ₜ[k] (b ≫ d)) = _
        rw [TensorProduct.lid_tmul, TensorProduct.lid_tmul, TensorProduct.lid_tmul,
          Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm]

instance : (unitAction k C).Additive where
  map_add {_ _ x y} := (TensorProduct.lid k _).map_add x y

/-- The action of `k` is an equivalence. -/
theorem unitAction_isEquivalence : (unitAction k C).IsEquivalence := by
  have : (unitAction k C).Faithful := ⟨fun h => (TensorProduct.lid k _).injective h⟩
  have : (unitAction k C).Full := ⟨fun g => (TensorProduct.lid k _).surjective g⟩
  have : (unitAction k C).EssSurj := ⟨fun x => ⟨⟨SingleObj.star k, x⟩, ⟨Iso.refl _⟩⟩⟩
  exact { }

/-- Property: the unit law. Tensoring with the one-object category `k` gives the Cauchy completion
of `C`, by an equivalence that takes `⋆ ⊠ x` to `i x`. -/
theorem exists_equivalence_unit_left :
    ∃ e : (cauchyTensor k (SingleObj k) C).carrier ≌ cauchyCompletion k C, ∀ x,
      Nonempty (e.functor.obj (cauchyTensor.pure k (SingleObj.star k) x) ≅
        (cauchyCompletion.incl k C).obj x) := by
  let G : (cauchyTensor k (SingleObj k) C).carrier ⥤ cauchyCompletion k C :=
    (functorExtension₂ _ _).obj (unitAction k C).mapMat_
  have := unitAction_isEquivalence k C
  have := mapMat_isEquivalence (unitAction k C)
  have : G.IsEquivalence := functorExtension₂_isEquivalence (unitAction k C).mapMat_
  refine ⟨G.asEquivalence, fun x => ⟨eqToIso (Karoubi.ext rfl ?_)⟩⟩
  erw [eqToHom_refl, Category.comp_id, Category.id_comp]
  exact (unitAction k C).mapMat_.map_id _

end Unit

section Homs

variable (K : Type) [Field K] {C : Type u} [Category.{v} C] [Preadditive C] [Linear K C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear K D]

/-- Property: the morphisms from `c ⊠ d` to `c' ⊠ d'` are `Hom(c, c') ⊗ Hom(d, d')`, with both
factors in the same direction. -/
theorem nonempty_hom_pure_linearEquiv (c c' : C) (d d' : D) :
    Nonempty ((cauchyTensor.pure K c d ⟶ cauchyTensor.pure K c' d') ≃ₗ[K]
      (c ⟶ c') ⊗[K] (d ⟶ d')) :=
  ⟨(CauchyTensorSanity.inclHomEquiv K (LinearTensor K C D) ⟨c, d⟩ ⟨c', d'⟩).symm⟩

/-- Property: morphisms between pure objects compose factor by factor, each in diagrammatic
order. -/
theorem incl_tmul_comp {c₁ c₂ c₃ : C} {d₁ d₂ d₃ : D} (a : c₁ ⟶ c₂) (b : d₁ ⟶ d₂)
    (a' : c₂ ⟶ c₃) (b' : d₂ ⟶ d₃) :
    ((cauchyCompletion.incl K (LinearTensor K C D)).map
        (a ⊗ₜ[K] b : (⟨c₁, d₁⟩ : LinearTensor K C D) ⟶ ⟨c₂, d₂⟩) :
          cauchyTensor.pure K c₁ d₁ ⟶ cauchyTensor.pure K c₂ d₂) ≫
      (cauchyCompletion.incl K (LinearTensor K C D)).map
        (a' ⊗ₜ[K] b' : (⟨c₂, d₂⟩ : LinearTensor K C D) ⟶ ⟨c₃, d₃⟩) =
      (cauchyCompletion.incl K (LinearTensor K C D)).map
        ((a ≫ a') ⊗ₜ[K] (b ≫ b') : (⟨c₁, d₁⟩ : LinearTensor K C D) ⟶ ⟨c₃, d₃⟩) := by
  refine ((cauchyCompletion.incl K (LinearTensor K C D)).map_comp _ _).symm.trans ?_
  congr 1

end Homs

section Values

/-- The arrow `0 ⟶ 1`, made `ℚ`-linear: no nonzero morphism goes back. -/
abbrev Arrow2 : Type := Free ℚ (Fin 2)

/-- Value: `C = k` and `D` the linearised arrow. A morphism goes from `⋆ ⊠ 0` to `⋆ ⊠ 1`, none
returns. A product that reverses the second factor exchanges the two. -/
theorem finrank_hom_pure_arrow :
    Module.finrank ℚ (cauchyTensor.pure ℚ (SingleObj.star ℚ) (Free.of ℚ (0 : Fin 2)) ⟶
        cauchyTensor.pure ℚ (SingleObj.star ℚ) (Free.of ℚ (1 : Fin 2))) = 1 ∧
      Module.finrank ℚ (cauchyTensor.pure ℚ (SingleObj.star ℚ) (Free.of ℚ (1 : Fin 2)) ⟶
        cauchyTensor.pure ℚ (SingleObj.star ℚ) (Free.of ℚ (0 : Fin 2))) = 0 := by
  obtain ⟨e⟩ := nonempty_hom_pure_linearEquiv ℚ (SingleObj.star ℚ) (SingleObj.star ℚ)
    (Free.of ℚ (0 : Fin 2)) (Free.of ℚ (1 : Fin 2))
  obtain ⟨e'⟩ := nonempty_hom_pure_linearEquiv ℚ (SingleObj.star ℚ) (SingleObj.star ℚ)
    (Free.of ℚ (1 : Fin 2)) (Free.of ℚ (0 : Fin 2))
  have h0 : Unique ((0 : Fin 2) ⟶ 1) := ⟨⟨homOfLE (by decide)⟩, fun _ => Subsingleton.elim _ _⟩
  have h1 : IsEmpty ((1 : Fin 2) ⟶ 0) := ⟨fun f => absurd (leOfHom f) (by decide)⟩
  rw [e.finrank_eq, e'.finrank_eq, Module.finrank_tensorProduct, Module.finrank_tensorProduct]
  change Module.finrank ℚ ℚ * Module.finrank ℚ (((0 : Fin 2) ⟶ 1) →₀ ℚ) = 1 ∧
    Module.finrank ℚ ℚ * Module.finrank ℚ (((1 : Fin 2) ⟶ 0) →₀ ℚ) = 0
  simp

/-- The matrix units of `M₂(ℚ)`. -/
abbrev M2 : Type := Matrix (Fin 2) (Fin 2) ℚ

/-- Value in a noncommutative hom algebra: `e₁₂` followed by `e₂₁` is `e₂₂` and is not `e₁₁`, in
the first factor of the tensor product of `M₂(ℚ)` with `ℚ` as in `M₂(ℚ)` itself. -/
theorem matrixUnit_comp :
    let A : LinearTensor ℚ (SingleObj M2) (SingleObj ℚ) := ⟨SingleObj.star _, SingleObj.star _⟩
    let e : Fin 2 → Fin 2 → (A ⟶ A) := fun i j =>
      (Matrix.single i j (1 : ℚ) : M2) ⊗ₜ[ℚ] (1 : ℚ)
    let P : (cauchyTensor ℚ (SingleObj M2) (SingleObj ℚ)).carrier :=
      cauchyTensor.pure ℚ (SingleObj.star M2) (SingleObj.star ℚ)
    let i : (A ⟶ A) → (P ⟶ P) := fun f => (cauchyCompletion.incl ℚ _).map f
    i (e 0 1) ≫ i (e 1 0) = i (e 1 1) ∧ i (e 0 1) ≫ i (e 1 0) ≠ i (e 0 0) := by
  intro A e P i
  have h : i (e 0 1) ≫ i (e 1 0) = i (e 1 1) := by
    refine (incl_tmul_comp ℚ (C := SingleObj M2) (D := SingleObj ℚ) _ _ _ _).trans ?_
    congr 1
    change (((Matrix.single 1 0 (1 : ℚ) : M2) * Matrix.single 0 1 1 : M2) ⊗ₜ[ℚ]
      ((1 : ℚ) * 1) : M2 ⊗[ℚ] ℚ) = _
    simp [e]
  refine ⟨h, fun h' => ?_⟩
  have h2 : e 1 1 = e 0 0 :=
    (CauchyTensorSanity.inclHomEquiv ℚ _ A A).injective (h.symm.trans h')
  have h3 := congrArg (TensorProduct.rid ℚ M2) h2
  simp only [e] at h3
  erw [TensorProduct.rid_tmul, TensorProduct.rid_tmul] at h3
  have := congrFun (congrFun h3 0) 0
  simp at this

end Values

end CategoryTheory.CauchyTensorLawSanity

namespace CategoryTheory.CauchyTensorLawSanity

open Idempotents Limits

/-- The comparison `liftIso` carries no sign or scalar: pushed into the idempotent completion of
`D`, it is the retraction of the chosen splitting followed by the projection of the one-fold
biproduct on its only summand. -/
theorem liftIso_hom_app_eq {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] {D : Type u'} [Category.{v'} D] [Preadditive D] [IsCauchyComplete D] (F : C ⥤ D)
    [F.Additive] (X : C) :
    ((toKaroubiEquivalence D).functor.map ((cauchyCompletion.liftIso k D F).hom.app X)).f =
      (((toKaroubiEquivalence D).counitIso.hom.app
        (((functorExtension₂ (Mat_ C) D).obj (cauchyCompletion.matLift D F)).obj
          ((cauchyCompletion.incl k C).obj X))).f :
            _ ⟶ ⨁ fun _ : PUnit.{1} => F.obj X) ≫
        biproduct.π (fun _ : PUnit.{1} => F.obj X) PUnit.unit := by
  let E := toKaroubiEquivalence D
  let M := (Mat_.embedding C).obj X
  let Y : D := (cauchyCompletion.matLift D F).obj M
  let T : Karoubi D := ((functorExtension₂ (Mat_ C) D).obj (cauchyCompletion.matLift D F)).obj
    ((cauchyCompletion.incl k C).obj X)
  let u : T ⟶ E.functor.obj Y := ((functorExtension₂CompWhiskeringLeftToKaroubiIso (Mat_ C) D).app
    (cauchyCompletion.matLift D F)).hom.app M
  let d : Y ⟶ F.obj X := biproduct.desc fun _ : PUnit.{1} => 𝟙 (F.obj X)
  have h : E.functor.map ((E.inverse.map u ≫ E.unitIso.inv.app Y ≫ 𝟙 Y) ≫ d) =
      E.counitIso.hom.app T ≫ u ≫ E.functor.map d := by simp
  refine (congrArg Karoubi.Hom.f h).trans ?_
  change (E.counitIso.hom.app T).f ≫ u.f ≫ d = _
  have hd : ∀ (P : D) (f : PUnit.{1} → D) [HasBiproduct f],
      ∀ (e : (⨁ f) ⟶ P) (hP : f PUnit.unit = P),
        biproduct.ι f PUnit.unit ≫ e = eqToHom hP →
          e = biproduct.π f PUnit.unit ≫ eqToHom hP := by
    intro P f _ e hP he
    refine biproduct.hom_ext' _ _ fun i => ?_
    cases i
    simp [he]
  have hd' : (𝟙 Y : Y ⟶ Y) ≫ d = biproduct.π (fun _ : PUnit.{1} => F.obj X) PUnit.unit :=
    (Category.id_comp d).trans ((hd (F.obj X) (fun _ => F.obj X) d rfl
      (biproduct.ι_desc _ _)).trans (Category.comp_id _))
  exact congrArg (fun g : Y ⟶ F.obj X => (E.counitIso.hom.app T).f ≫ g) hd'

end CategoryTheory.CauchyTensorLawSanity

end LawTests

end

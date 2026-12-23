/-
The symmetric monoidal category of surfaces with a spin structure and a p₁-structure.
-/
import Canon.Lemmas.Bordism.SpinP1.ProductSpin
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The symmetric monoidal structure on spin surfaces with `p₁`-structure

The category of closed oriented surfaces with a spin structure and a `p₁`-structure is symmetric
monoidal under disjoint union.  The structural isomorphisms are the classes of the mapping cylinders
of the canonical diffeomorphisms.

## Main definitions

* `BordismB.SpinP1Surface.sumHom f g`: the disjoint union of two morphisms.
* `BordismB.SpinP1Surface.monoidalCategory`, `BordismB.SpinP1Surface.symmetricCategory`: the
  symmetric monoidal structure.

## Main results

* `BordismB.SpinP1Bordism.IsSum.homMk_eq`: all disjoint unions of two bordisms represent the
  disjoint union of their morphisms.
* `BordismB.SpinP1Surface.isSum_iff_union_eq_tensorObj`: the unions of the structures of two
  surfaces give their monoidal product.
-/

open Set Manifold CategoryTheory MonoidalCategory BordismB.ClosedOrientedManifold
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

namespace SpinP1Surface

variable {S T U S' T' U' : SpinP1Surface}

/-- The **disjoint union** of two morphisms. -/
def sumHom (f : S ⟶ T) (g : S' ⟶ T') : S.sum S' ⟶ T.sum T' :=
  Quotient.map₂ (fun W W' => (W.exists_isSum W' (S.isSum_sum S') (T.isSum_sum T')).choose)
    (fun W _ h W' _ h' => Supplements.SpinP1.equiv_of_isSum
      (W.exists_isSum W' (S.isSum_sum S') (T.isSum_sum T')).choose_spec
      (SpinP1Bordism.exists_isSum _ _ (S.isSum_sum S') (T.isSum_sum T')).choose_spec h h') f g

/-- **All disjoint unions of two bordisms represent the disjoint union of their morphisms.** -/
theorem _root_.BordismB.SpinP1Bordism.IsSum.homMk_eq {W : SpinP1Bordism S T}
    {W' : SpinP1Bordism S' T'} {X : SpinP1Bordism (S.sum S') (T.sum T')} (h : W.IsSum W' X) :
    homMk X = sumHom (homMk W) (homMk W') :=
  homMk_eq_iff.2 (Supplements.SpinP1.equiv_of_isSum h
    (W.exists_isSum W' (S.isSum_sum S') (T.isSum_sum T')).choose_spec (.refl _) (.refl _))

theorem exists_homMk_sumHom (W : SpinP1Bordism S T) (W' : SpinP1Bordism S' T') :
    ∃ X : SpinP1Bordism (S.sum S') (T.sum T'), W.IsSum W' X ∧
      sumHom (homMk W) (homMk W') = homMk X :=
  ⟨_, (W.exists_isSum W' (S.isSum_sum S') (T.isSum_sum T')).choose_spec, rfl⟩

theorem sumHom_id (S S' : SpinP1Surface) : sumHom (𝟙 S) (𝟙 S') = 𝟙 (S.sum S') :=
  homMk_eq_iff.2 (SpinP1Bordism.equiv_cylinder_of_isSum
    (SpinP1Bordism.exists_isSum _ _ (S.isSum_sum S') (S.isSum_sum S')).choose_spec)

theorem sumHom_comp (f : S ⟶ T) (g : T ⟶ U) (f' : S' ⟶ T') (g' : T' ⟶ U') :
    sumHom (f ≫ g) (f' ≫ g') = sumHom f f' ≫ sumHom g g' := by
  obtain ⟨W, rfl⟩ := homMk_surjective f
  obtain ⟨V, rfl⟩ := homMk_surjective g
  obtain ⟨W', rfl⟩ := homMk_surjective f'
  obtain ⟨V', rfl⟩ := homMk_surjective g'
  obtain ⟨Z, _, _, hZ⟩ := W.exists_isGluing V
  obtain ⟨Z', _, _, hZ'⟩ := W'.exists_isGluing V'
  obtain ⟨X, hX, eX⟩ := exists_homMk_sumHom W W'
  obtain ⟨Y, hY, eY⟩ := exists_homMk_sumHom V V'
  obtain ⟨A, hA, eA⟩ := exists_homMk_sumHom Z Z'
  obtain ⟨G, _, _, hG⟩ := X.exists_isGluing Y
  rw [← hZ.homMk_eq, ← hZ'.homMk_eq, eX, eY, eA, ← hG.homMk_eq]
  exact (homMk_eq_iff.2 (Supplements.SpinP1.equiv_of_isGluing_isSum (S.isSum_sum S')
    (U.isSum_sum U') hX hY hA hZ hZ' hG)).symm

/-- The disjoint union of the morphisms of two diffeomorphisms. -/
theorem sumHom_ofDiffeo {f : S.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.manifold.carrier}
    {g : S'.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T'.manifold.carrier} (hf : S.Carries T f)
    (hg : S'.Carries T' g) :
    sumHom (ofDiffeo f hf) (ofDiffeo g hg) = ofDiffeo (sumCongr f g) (hf.sumCongr hg) := by
  obtain ⟨X, hX, eX⟩ := exists_homMk_sumHom
    ((SpinP1Bordism.cylinder T).relabelIn f hf.preserves.orientation hf.isPullback)
    ((SpinP1Bordism.cylinder T').relabelIn g hg.preserves.orientation hg.isPullback)
  obtain ⟨Y, hY, eY⟩ := exists_homMk_sumHom (SpinP1Bordism.cylinder T) (SpinP1Bordism.cylinder T')
  have eY : homMk Y = 𝟙 (T.sum T') := eY.symm.trans (sumHom_id T T')
  suffices h : homMk X ≫ ofDiffeo (Diffeomorph.refl _ _ _) (.refl (T.sum T')) =
      ofDiffeo (sumCongr f g) (hf.sumCongr hg) ≫ homMk Y by
    rw [ofDiffeo_refl, Category.comp_id, eY, Category.comp_id] at h
    exact eX.trans h
  refine homMk_comp_ofDiffeo_eq (hf.sumCongr hg) (.refl _) ?_
  obtain ⟨β, q, _, _, _, _, ⟨hβ, hβ'⟩, ⟨hq, hq'⟩, rfl⟩ := hX
  obtain ⟨γ, r, _, _, _, _, ⟨hγ, hγ'⟩, ⟨hr, hr'⟩, rfl⟩ := hY
  obtain rfl := hβ.eq_sum hβ'
  obtain rfl := hγ.eq_sum hγ'
  refine ⟨Diffeomorph.refl _ _ _, Orientation.Preserves.id _, ?_, ?_,
    Supplements.SpinP1.isPullback_of_summands
      ((SpinP1Bordism.cylinder T).relabelIn f hf.preserves.orientation hf.isPullback).toSpinBordism
      ((SpinP1Bordism.cylinder T').relabelIn g hg.preserves.orientation hg.isPullback).toSpinBordism
      (Y := (cylinder T.manifold).sum (cylinder T'.manifold)) (Orientation.Preserves.id _)
      contMDiff_id hq hq' (hr.mono (endFrames_relabelIn_subset hf.preserves.orientation))
      (hr'.mono (endFrames_relabelIn_subset hg.preserves.orientation)),
    Supplements.SpinP1.isPullback_id _⟩
  · rintro t (y | y) <;> rfl
  · rintro t (y | y) <;> rfl

theorem sumHom_ofDiffeo_id {f : S.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.manifold.carrier}
    (hf : S.Carries T f) (U : SpinP1Surface) : sumHom (ofDiffeo f hf) (𝟙 U) =
      ofDiffeo (sumCongr f (Diffeomorph.refl _ _ _)) (hf.sumCongr (.refl U)) := by
  rw [← sumHom_ofDiffeo hf (.refl U), ofDiffeo_refl]

theorem sumHom_id_ofDiffeo (U : SpinP1Surface)
    {f : S.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.manifold.carrier} (hf : S.Carries T f) :
    sumHom (𝟙 U) (ofDiffeo f hf) =
      ofDiffeo (sumCongr (Diffeomorph.refl _ _ _) f) (Carries.sumCongr (.refl U) hf) := by
  rw [← sumHom_ofDiffeo (.refl U) hf, ofDiffeo_refl]

theorem sumHom_comm (f : S ⟶ T) (g : S' ⟶ T') :
    sumHom f g ≫ ofDiffeo _ (T.carries_sumComm T') =
      ofDiffeo _ (S.carries_sumComm S') ≫ sumHom g f := by
  obtain ⟨W, rfl⟩ := homMk_surjective f
  obtain ⟨W', rfl⟩ := homMk_surjective g
  obtain ⟨X, hX, eX⟩ := exists_homMk_sumHom W W'
  obtain ⟨Y, hY, eY⟩ := exists_homMk_sumHom W' W
  rw [eX, eY]
  exact homMk_comp_ofDiffeo_eq _ _ (Supplements.SpinP1.exists_sumComm hX hY)

theorem sumHom_assoc (f : S ⟶ T) (g : S' ⟶ T') (h : U ⟶ U') :
    sumHom (sumHom f g) h ≫ ofDiffeo _ (T.carries_sumAssoc T' U') =
      ofDiffeo _ (S.carries_sumAssoc S' U) ≫ sumHom f (sumHom g h) := by
  obtain ⟨W, rfl⟩ := homMk_surjective f
  obtain ⟨W', rfl⟩ := homMk_surjective g
  obtain ⟨W'', rfl⟩ := homMk_surjective h
  obtain ⟨X, hX, eX⟩ := exists_homMk_sumHom W W'
  obtain ⟨Y, hY, eY⟩ := exists_homMk_sumHom W' W''
  rw [eX, eY]
  obtain ⟨Z, hZ, eZ⟩ := exists_homMk_sumHom X W''
  obtain ⟨Z', hZ', eZ'⟩ := exists_homMk_sumHom W Y
  rw [eZ, eZ']
  exact homMk_comp_ofDiffeo_eq _ _ (Supplements.SpinP1.exists_sumAssoc hX hY hZ hZ')

theorem sumHom_empty (f : S ⟶ T) : sumHom f (𝟙 empty) ≫ ofDiffeo _ T.carries_sumEmpty =
    ofDiffeo _ S.carries_sumEmpty ≫ f := by
  obtain ⟨W, rfl⟩ := homMk_surjective f
  obtain ⟨X, hX, eX⟩ := exists_homMk_sumHom W (SpinP1Bordism.cylinder empty)
  have : IsEmpty (SpinP1Bordism.cylinder empty).bordism.carrier := isEmpty_cylinder_empty 2
  rw [id_eq_homMk, eX]
  exact homMk_comp_ofDiffeo_eq _ _ (Supplements.SpinP1.exists_sumEmpty hX)

theorem empty_sumHom (f : S ⟶ T) : sumHom (𝟙 empty) f ≫ ofDiffeo _ T.carries_emptySum =
    ofDiffeo _ S.carries_emptySum ≫ f := by
  obtain ⟨W, rfl⟩ := homMk_surjective f
  obtain ⟨X, hX, eX⟩ := exists_homMk_sumHom (SpinP1Bordism.cylinder empty) W
  have : IsEmpty (SpinP1Bordism.cylinder empty).bordism.carrier := isEmpty_cylinder_empty 2
  rw [id_eq_homMk, eX]
  exact homMk_comp_ofDiffeo_eq _ _ (Supplements.SpinP1.exists_emptySum hX)

/-- The **monoidal structure by disjoint union**, with the surface without points as unit. -/
instance monoidalCategory : MonoidalCategory SpinP1Surface where
  tensorObj S T := S.sum T
  whiskerLeft S _ _ g := sumHom (𝟙 S) g
  whiskerRight f T := sumHom f (𝟙 T)
  tensorHom f g := sumHom f g
  tensorUnit := empty
  associator S T U := isoOfDiffeo _ (S.carries_sumAssoc T U)
  leftUnitor S := isoOfDiffeo _ S.carries_emptySum
  rightUnitor S := isoOfDiffeo _ S.carries_sumEmpty
  tensorHom_def f g := by
    rw [← sumHom_comp, Category.comp_id, Category.id_comp]
  id_tensorHom_id := sumHom_id
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := (sumHom_comp f₁ g₁ f₂ g₂).symm
  whiskerLeft_id := sumHom_id
  id_whiskerRight := sumHom_id
  associator_naturality := sumHom_assoc
  leftUnitor_naturality := empty_sumHom
  rightUnitor_naturality := sumHom_empty
  pentagon W X Y Z := by
    show sumHom (ofDiffeo _ (W.carries_sumAssoc X Y)) (𝟙 Z) ≫
        ofDiffeo _ (W.carries_sumAssoc (X.sum Y) Z) ≫
          sumHom (𝟙 W) (ofDiffeo _ (X.carries_sumAssoc Y Z)) =
      ofDiffeo _ ((W.sum X).carries_sumAssoc Y Z) ≫ ofDiffeo _ (W.carries_sumAssoc X (Y.sum Z))
    rw [sumHom_ofDiffeo_id, sumHom_id_ofDiffeo, ofDiffeo_comp_ofDiffeo, ofDiffeo_comp_ofDiffeo,
      ofDiffeo_comp_ofDiffeo]
    refine ofDiffeo_congr ?_ _ _
    rintro (((x | x) | x) | x) <;> rfl
  triangle X Y := by
    refine ((congrArg (ofDiffeo _ (X.carries_sumAssoc empty Y) ≫ ·)
      (sumHom_id_ofDiffeo X Y.carries_emptySum)).trans (ofDiffeo_comp_ofDiffeo _ _)).trans
        ((ofDiffeo_congr ?_ _ _).trans (sumHom_ofDiffeo_id X.carries_sumEmpty Y).symm)
    have : IsEmpty empty.manifold.carrier := ExtendedSurface.isEmpty_surface_empty
    rintro ((x | x) | x)
    · rfl
    · exact isEmptyElim x
    · rfl

/-- **Unions of structures are monoidal products**: a spin structure and a `p₁`-structure on the
disjoint union of two surfaces are the unions of those of the surfaces exactly if with them the
disjoint union is the monoidal product. -/
theorem isSum_iff_union_eq_tensorObj {σ α} : S.IsSum S' σ α ↔ S.union S' σ α = S ⊗ S' := by
  refine ⟨IsSum.eq_sum, fun h => ?_⟩
  injection h with _ h1 h2
  subst h1 h2
  exact S.isSum_sum S'

/-- The **symmetry** exchanges the parts of a disjoint union. -/
instance symmetricCategory : SymmetricCategory SpinP1Surface where
  braiding S T := isoOfDiffeo _ (S.carries_sumComm T)
  braiding_naturality_right S _ _ g := sumHom_comm (𝟙 S) g
  braiding_naturality_left f T := sumHom_comm f (𝟙 T)
  hexagon_forward X Y Z := by
    show ofDiffeo _ (X.carries_sumAssoc Y Z) ≫ ofDiffeo _ (X.carries_sumComm (Y.sum Z)) ≫
        ofDiffeo _ (Y.carries_sumAssoc Z X) =
      sumHom (ofDiffeo _ (X.carries_sumComm Y)) (𝟙 Z) ≫ ofDiffeo _ (Y.carries_sumAssoc X Z) ≫
        sumHom (𝟙 Y) (ofDiffeo _ (X.carries_sumComm Z))
    rw [sumHom_ofDiffeo_id, sumHom_id_ofDiffeo, ofDiffeo_comp_ofDiffeo, ofDiffeo_comp_ofDiffeo,
      ofDiffeo_comp_ofDiffeo, ofDiffeo_comp_ofDiffeo]
    refine ofDiffeo_congr ?_ _ _
    rintro ((x | x) | x) <;> rfl
  hexagon_reverse X Y Z := by
    show ofDiffeo _ (X.carries_sumAssoc Y Z).symm ≫ ofDiffeo _ ((X.sum Y).carries_sumComm Z) ≫
        ofDiffeo _ (Z.carries_sumAssoc X Y).symm =
      sumHom (𝟙 X) (ofDiffeo _ (Y.carries_sumComm Z)) ≫ ofDiffeo _ (X.carries_sumAssoc Z Y).symm ≫
        sumHom (ofDiffeo _ (X.carries_sumComm Z)) (𝟙 Y)
    rw [sumHom_ofDiffeo_id, sumHom_id_ofDiffeo, ofDiffeo_comp_ofDiffeo, ofDiffeo_comp_ofDiffeo,
      ofDiffeo_comp_ofDiffeo, ofDiffeo_comp_ofDiffeo]
    refine ofDiffeo_congr ?_ _ _
    rintro (x | x | x) <;> rfl
  symmetry X Y := by
    show ofDiffeo _ (X.carries_sumComm Y) ≫ ofDiffeo _ (Y.carries_sumComm X) = 𝟙 (X.sum Y)
    rw [ofDiffeo_comp_ofDiffeo, ← ofDiffeo_refl _ (.refl _)]
    refine ofDiffeo_congr ?_ _ _
    rintro (x | x) <;> rfl

end SpinP1Surface

end BordismB

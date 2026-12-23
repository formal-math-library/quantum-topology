/-
Two objects of a Drinfeld centre with isomorphic underlying objects: where their half-braidings
agree, and where they differ by a sign.
-/
import Canon.Lemmas.ModularExtension.Sixteen.Structure
import Canon.Lemmas.TensorCat.CentralizerCharge

/-!
# Two half-braidings on one object

Let `G` and `G'` be objects of the Drinfeld centre of a monoidal category `F` and
`u : G ≅ G'` an isomorphism of their underlying objects in `F`.  The half-braidings of `G` and
`G'` *agree* at an object `U` of `F` when `u` commutes with them at `U`:
`u ▷ U ≫ σ'_U = σ_U ≫ U ◁ u`; they *differ by a sign* at `U` when
`u ▷ U ≫ σ'_U = -(σ_U ≫ U ◁ u)`.

* `TensorCat.DrinfeldCenter.centralize_iff_of_iso`: an object `Y` of the centre that centralizes
  `G'` centralizes `G` exactly when the two half-braidings agree at the underlying object of
  `Y`.
* `TensorCat.DrinfeldCenter.whiskerRight_comp_halfBraiding_eq_of_centralize`: for an object `W`
  of the centre that centralizes `G`, the half-braiding of `G'` at the underlying object of `W`
  is that of `G` followed by the double braiding of `W` and `G'`; so the two agree there when
  `W` centralizes `G'` and differ by a sign when the double braiding of `W` and `G'` is `-1`.
* `TensorCat.DrinfeldCenter.eq_zero_of_halfBraiding_eq_neg`: if the underlying object of `G`
  has tensor square the unit object, there is no non-zero morphism from an object where the
  half-braidings agree to one where they differ by a sign.
* `TensorCat.DrinfeldCenter.braiding_self_eq_neg_of_iso`: if `G` centralizes `G'` and the
  braiding of `G'` with itself is `-𝟙`, the braiding of `G` with itself is `-𝟙`.
-/

universe v u

namespace TensorCat

namespace DrinfeldCenter

open CategoryTheory MonoidalCategory

variable {F : Type u} [Category.{v} F] [MonoidalCategory F] {G G' : DrinfeldCenter F}
  (u : (forget F).obj G ≅ (forget F).obj G')

/-- An object `Y` of a Drinfeld centre that centralizes `G'` centralizes an object `G` with the
same underlying object, up to the isomorphism `u`, if and only if `u` commutes with the
half-braidings of `G` and `G'` at the underlying object of `Y`. -/
theorem centralize_iff_of_iso {Y : DrinfeldCenter F} (hY : Centralize Y G') :
    Centralize Y G ↔
      u.hom ▷ (forget F).obj Y ≫ (halfBraiding G' ((forget F).obj Y)).hom =
        (halfBraiding G ((forget F).obj Y)).hom ≫ (forget F).obj Y ◁ u.hom := by
  have key : (forget F).obj Y ◁ u.hom ≫ (halfBraiding G' ((forget F).obj Y)).inv =
      (halfBraiding Y ((forget F).obj G)).hom ≫ u.hom ▷ (forget F).obj Y := by
    rw [← (centralize_iff_halfBraiding Y G').1 hY]
    exact halfBraiding_naturality Y u.hom
  rw [centralize_iff_halfBraiding]
  constructor
  · intro h
    rw [h] at key
    calc u.hom ▷ (forget F).obj Y ≫ (halfBraiding G' ((forget F).obj Y)).hom
        = (halfBraiding G ((forget F).obj Y)).hom ≫
            ((halfBraiding G ((forget F).obj Y)).inv ≫ u.hom ▷ (forget F).obj Y) ≫
              (halfBraiding G' ((forget F).obj Y)).hom := by
          rw [Category.assoc, Iso.hom_inv_id_assoc]
      _ = (halfBraiding G ((forget F).obj Y)).hom ≫ (forget F).obj Y ◁ u.hom := by
          rw [← key, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · intro h
    have h' : (halfBraiding G ((forget F).obj Y)).inv ≫ u.hom ▷ (forget F).obj Y =
        (forget F).obj Y ◁ u.hom ≫ (halfBraiding G' ((forget F).obj Y)).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact h
    have : IsIso (u.hom ▷ (forget F).obj Y) := inferInstance
    rw [← cancel_mono (u.hom ▷ (forget F).obj Y), ← key, h']

/-- For an object `W` of a Drinfeld centre that centralizes `G`, the half-braiding of an object
`G'` with the same underlying object as `G`, up to the isomorphism `u`, at the underlying
object of `W` is the half-braiding of `G` there followed by the double braiding of `W` and
`G'`. -/
theorem whiskerRight_comp_halfBraiding_eq_of_centralize {W : DrinfeldCenter F}
    (hW : Centralize W G) :
    u.hom ▷ (forget F).obj W ≫ (halfBraiding G' ((forget F).obj W)).hom =
      (halfBraiding G ((forget F).obj W)).hom ≫ (forget F).obj W ◁ u.hom ≫
        (halfBraiding W ((forget F).obj G')).hom ≫ (halfBraiding G' ((forget F).obj W)).hom := by
  have h1 : (forget F).obj W ◁ u.hom ≫ (halfBraiding W ((forget F).obj G')).hom =
      (halfBraiding G ((forget F).obj W)).inv ≫ u.hom ▷ (forget F).obj W := by
    rw [← (centralize_iff_halfBraiding W G).1 hW]
    exact halfBraiding_naturality W u.hom
  rw [reassoc_of% h1, Iso.hom_inv_id_assoc]

/-- If `W` centralizes both `G` and `G'`, the isomorphism `u` of their underlying objects
commutes with their half-braidings at the underlying object of `W`. -/
theorem whiskerRight_comp_halfBraiding_of_centralize {W : DrinfeldCenter F}
    (hW : Centralize W G) (hW' : Centralize W G') :
    u.hom ▷ (forget F).obj W ≫ (halfBraiding G' ((forget F).obj W)).hom =
      (halfBraiding G ((forget F).obj W)).hom ≫ (forget F).obj W ◁ u.hom := by
  have h : (halfBraiding W ((forget F).obj G')).hom ≫ (halfBraiding G' ((forget F).obj W)).hom =
      𝟙 ((forget F).obj W ⊗ (forget F).obj G') := congrArg (forget F).map hW'
  rw [whiskerRight_comp_halfBraiding_eq_of_centralize u hW, h, Category.comp_id]

/-- If the isomorphism `u` of the underlying objects of `G` and `G'` commutes with their
half-braidings at an object `U`, it commutes with them at every object isomorphic to `U`. -/
theorem whiskerRight_comp_halfBraiding_of_iso {U V : F} (w : U ≅ V)
    (hU : u.hom ▷ U ≫ (halfBraiding G' U).hom = (halfBraiding G U).hom ≫ U ◁ u.hom) :
    u.hom ▷ V ≫ (halfBraiding G' V).hom = (halfBraiding G V).hom ≫ V ◁ u.hom := by
  have h1 : (halfBraiding G' V).hom =
      (forget F).obj G' ◁ w.inv ≫ (halfBraiding G' U).hom ≫ w.hom ▷ (forget F).obj G' := by
    rw [halfBraiding_naturality_assoc G' w.inv, ← comp_whiskerRight, w.inv_hom_id,
      id_whiskerRight, Category.comp_id]
  have h2 : (halfBraiding G V).hom =
      (forget F).obj G ◁ w.inv ≫ (halfBraiding G U).hom ≫ w.hom ▷ (forget F).obj G := by
    rw [halfBraiding_naturality_assoc G w.inv, ← comp_whiskerRight, w.inv_hom_id,
      id_whiskerRight, Category.comp_id]
  rw [h1, h2, ← whisker_exchange_assoc, reassoc_of% hU, Category.assoc, Category.assoc,
    whisker_exchange]

section Preadditive

variable [Preadditive F] [MonoidalPreadditive F]

/-- If `W` centralizes `G` and the double braiding of `W` and `G'` is `-1`, the isomorphism `u`
of the underlying objects of `G` and `G'` anticommutes with their half-braidings at the
underlying object of `W`. -/
theorem whiskerRight_comp_halfBraiding_eq_neg_of_centralize {W : DrinfeldCenter F}
    (hW : Centralize W G) (hW' : (β_ W G').hom ≫ (β_ G' W).hom = -𝟙 (W ⊗ G')) :
    u.hom ▷ (forget F).obj W ≫ (halfBraiding G' ((forget F).obj W)).hom =
      -((halfBraiding G ((forget F).obj W)).hom ≫ (forget F).obj W ◁ u.hom) := by
  have h : (halfBraiding W ((forget F).obj G')).hom ≫ (halfBraiding G' ((forget F).obj W)).hom =
      -𝟙 ((forget F).obj W ⊗ (forget F).obj G') := congrArg (forget F).map hW'
  rw [whiskerRight_comp_halfBraiding_eq_of_centralize u hW, h, Preadditive.comp_neg,
    Preadditive.comp_neg, Category.comp_id]

variable [Linear ℂ F]

/-- Let the underlying object of `G` have tensor square the unit object.  If the isomorphism
`u` of the underlying objects of `G` and `G'` commutes with their half-braidings at `U` and
anticommutes with them at `V`, every morphism from `U` to `V` is zero. -/
theorem eq_zero_of_halfBraiding_eq_neg (e : (forget F).obj G ⊗ (forget F).obj G ≅ 𝟙_ F)
    {U V : F}
    (hU : u.hom ▷ U ≫ (halfBraiding G' U).hom = (halfBraiding G U).hom ≫ U ◁ u.hom)
    (hV : u.hom ▷ V ≫ (halfBraiding G' V).hom = -((halfBraiding G V).hom ≫ V ◁ u.hom))
    (g : U ⟶ V) : g = 0 := by
  apply Sixteen.eq_zero_of_whiskerLeft_eq_zero e
  have h1 : (forget F).obj G ◁ g ≫ (halfBraiding G V).hom ≫ V ◁ u.hom =
      -((forget F).obj G ◁ g ≫ (halfBraiding G V).hom ≫ V ◁ u.hom) := by
    calc (forget F).obj G ◁ g ≫ (halfBraiding G V).hom ≫ V ◁ u.hom
        = (halfBraiding G U).hom ≫ U ◁ u.hom ≫ g ▷ (forget F).obj G' := by
          rw [reassoc_of% (halfBraiding_naturality G g), whisker_exchange]
      _ = u.hom ▷ U ≫ (forget F).obj G' ◁ g ≫ (halfBraiding G' V).hom := by
          rw [← reassoc_of% hU, halfBraiding_naturality G' g]
      _ = (forget F).obj G ◁ g ≫ u.hom ▷ V ≫ (halfBraiding G' V).hom := by
          rw [whisker_exchange_assoc]
      _ = -((forget F).obj G ◁ g ≫ (halfBraiding G V).hom ≫ V ◁ u.hom) := by
          rw [hV, Preadditive.comp_neg]
  have h2 : (2 : ℂ) • ((forget F).obj G ◁ g ≫ (halfBraiding G V).hom ≫ V ◁ u.hom) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h1]
    exact neg_add_cancel _
  have h3 := (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have : IsIso ((halfBraiding G V).hom ≫ V ◁ u.hom) := inferInstance
  rw [← cancel_mono ((halfBraiding G V).hom ≫ V ◁ u.hom), Limits.zero_comp]
  exact h3

omit [Linear ℂ F] in
include u in
/-- If `G` centralizes an object `G'` with the same underlying object, up to the isomorphism
`u`, and the braiding of `G'` with itself is `-𝟙`, then the braiding of `G` with itself is
`-𝟙`. -/
theorem braiding_self_eq_neg_of_iso (hc : Centralize G G')
    (hβ : (β_ G' G').hom = -𝟙 (G' ⊗ G')) : (β_ G G).hom = -𝟙 (G ⊗ G) := by
  apply hom_ext
  change (halfBraiding G ((forget F).obj G)).hom = -𝟙 ((forget F).obj G ⊗ (forget F).obj G)
  have h1 : (forget F).obj G ◁ u.hom ≫ (halfBraiding G' ((forget F).obj G)).inv =
      (halfBraiding G ((forget F).obj G)).hom ≫ u.hom ▷ (forget F).obj G := by
    rw [← (centralize_iff_halfBraiding G G').1 hc]
    exact halfBraiding_naturality G u.hom
  have h2 : (forget F).obj G' ◁ u.hom ≫ (halfBraiding G' ((forget F).obj G')).hom =
      (halfBraiding G' ((forget F).obj G)).hom ≫ u.hom ▷ (forget F).obj G' :=
    halfBraiding_naturality G' u.hom
  have h3 : (halfBraiding G' ((forget F).obj G')).hom =
      -𝟙 ((forget F).obj G' ⊗ (forget F).obj G') :=
    congrArg (forget F).map hβ
  rw [h3, Preadditive.comp_neg, Category.comp_id] at h2
  have h4 : (halfBraiding G' ((forget F).obj G)).inv ≫ (forget F).obj G' ◁ u.hom =
      -(u.hom ▷ (forget F).obj G') := by
    rw [Iso.inv_comp_eq, Preadditive.comp_neg, ← h2, neg_neg]
  have h5 : (forget F).obj G ◁ u.hom ≫ (halfBraiding G' ((forget F).obj G)).inv =
      -(u.hom ▷ (forget F).obj G) := by
    have : IsIso ((forget F).obj G' ◁ u.hom) := inferInstance
    rw [← cancel_mono ((forget F).obj G' ◁ u.hom), Category.assoc, h4, Preadditive.comp_neg,
      Preadditive.neg_comp, whisker_exchange]
  have : IsIso (u.hom ▷ (forget F).obj G) := inferInstance
  rw [← cancel_mono (u.hom ▷ (forget F).obj G), ← h1, h5, Preadditive.neg_comp,
    Category.id_comp]

end Preadditive

end DrinfeldCenter

end TensorCat

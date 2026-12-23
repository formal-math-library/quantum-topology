/-
An adjunction between labelled 1-morphisms gives a universal unit of bimodule categories.
-/
import Canon.Bridge.Proofs.TensorCat.TC.Composite
import Canon.FusionFieldTheory.Framed.Proofs.Converse.CompositeIso
import Canon.FusionFieldTheory.Framed.Proofs.Converse.TwoClasses
import Canon.Lemmas.FusionFieldTheory.Converse.UniversalObject
import Canon.Lemmas.TensorCat.FiniteModules.VectLinearFunctor
import Canon.Lemmas.TensorCat.InducedFunctorExistence
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Universal units from adjunctions in a bicategory of a presentation

Let the spaces of 1-morphisms between `Vect` and `E` of a presentation be read as categories of
1-morphisms of a bicategory, composition of witnesses becoming composition of 1-morphisms. An
adjunction between labelled 1-morphisms then gives a composite of the two bimodule categories
with an object that is universal on both sides.

* `FusionFieldTheory.exists_bimoduleFunctor_unit_iso`: bimodule functors out of `Vect`.
* `FusionFieldTheory.exists_isUniversal_of_adjunction`: the universal object.
* `FusionFieldTheory.exists_isUniversal_of_adjunction_iso`: one side given up to isomorphism.
-/

namespace FusionFieldTheory

open CategoryTheory CategoryTheory.Limits Bicategory HigherCat
  HigherCat.NUpleSimplicialSpace TensorCat TensorCat.FinBimodCat

open scoped MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction

universe w u v

section Bicategory

variable {B : Type*} [Bicategory B] {a b : B} {l : a ⟶ b} {r : b ⟶ a}

/-- A morphism from the identity to a composite with the right adjoint is the unit followed by the
whiskering of a morphism out of the left adjoint. -/
theorem exists_unit_comp_whiskerRight (adj : Bicategory.Adjunction l r) {n : a ⟶ b}
    (x : 𝟙 a ⟶ n ≫ r) : ∃ φ : l ⟶ n, adj.unit ≫ φ ▷ r = x := by
  refine ⟨(λ_ l).inv ≫ adj.homEquiv₂.symm x, ?_⟩
  calc adj.unit ≫ ((λ_ l).inv ≫ adj.homEquiv₂.symm x) ▷ r
      = adj.homEquiv₂ (adj.homEquiv₂.symm x) := by
        rw [Bicategory.Adjunction.homEquiv₂_apply, Bicategory.comp_whiskerRight,
          Bicategory.id_whiskerLeft]
        simp
    _ = x := Equiv.apply_symm_apply _ _

/-- A morphism from the identity to a composite with the left adjoint is the unit followed by the
whiskering of a morphism out of the right adjoint. -/
theorem exists_unit_comp_whiskerLeft (adj : Bicategory.Adjunction l r) {n : b ⟶ a}
    (x : 𝟙 a ⟶ l ≫ n) : ∃ φ : r ⟶ n, adj.unit ≫ l ◁ φ = x := by
  refine ⟨(ρ_ r).inv ≫ adj.homEquiv₁ x, ?_⟩
  calc adj.unit ≫ l ◁ ((ρ_ r).inv ≫ adj.homEquiv₁ x)
      = adj.homEquiv₁.symm (adj.homEquiv₁ x) := by
        rw [Bicategory.Adjunction.homEquiv₁_symm_apply, Bicategory.whiskerLeft_comp,
          Bicategory.whiskerRight_id]
        simp
    _ = x := Equiv.symm_apply_apply _ _

/-- An adjunction transports along isomorphisms of its two 1-morphisms, and its unit with them. -/
theorem exists_adjunction_of_iso (adj : Bicategory.Adjunction l r) {l' : a ⟶ b} {r' : b ⟶ a}
    (p : l ≅ l') (j : r ≅ r') : ∃ adj' : Bicategory.Adjunction l' r',
      adj'.unit = adj.unit ≫ p.hom ▷ r ≫ l' ◁ j.hom := by
  refine ⟨{ unit := adj.unit ≫ p.hom ▷ r ≫ l' ◁ j.hom
            counit := j.inv ▷ l' ≫ r ◁ p.inv ≫ adj.counit
            left_triangle := ?_
            right_triangle := ?_ }, rfl⟩
  · calc _ = 𝟙 _ ⊗≫ adj.unit ▷ l' ⊗≫ p.hom ▷ r ▷ l' ⊗≫ l' ◁ (j.hom ≫ j.inv) ▷ l' ⊗≫
            (l' ◁ r ◁ p.inv ≫ l' ◁ adj.counit) ⊗≫ 𝟙 _ := by dsimp [leftZigzag]; bicategory
      _ = 𝟙 _ ⊗≫ adj.unit ▷ l' ⊗≫ (p.hom ▷ (r ≫ l') ≫ l' ◁ (r ◁ p.inv ≫ adj.counit)) ⊗≫
            𝟙 _ := by rw [Iso.hom_inv_id]; bicategory
      _ = 𝟙 _ ⊗≫ (adj.unit ▷ l' ≫ (l ≫ r) ◁ p.inv) ⊗≫ l ◁ adj.counit ⊗≫ p.hom ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ p.inv ⊗≫ leftZigzag adj.unit adj.counit ⊗≫ p.hom ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (p.inv ≫ p.hom) ⊗≫ 𝟙 _ := by rw [adj.left_triangle]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  · calc _ = 𝟙 _ ⊗≫ r' ◁ adj.unit ⊗≫ r' ◁ p.hom ▷ r ⊗≫
            (r' ◁ l' ◁ j.hom ≫ (j.inv ▷ (l' ≫ r'))) ⊗≫ r ◁ p.inv ▷ r' ⊗≫
              adj.counit ▷ r' ⊗≫ 𝟙 _ := by dsimp [rightZigzag]; bicategory
      _ = 𝟙 _ ⊗≫ r' ◁ adj.unit ⊗≫ (r' ◁ (p.hom ▷ r) ≫ j.inv ▷ (l' ≫ r)) ⊗≫
            r ◁ (l' ◁ j.hom ≫ p.inv ▷ r') ⊗≫ adj.counit ▷ r' ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (r' ◁ adj.unit ≫ j.inv ▷ (l ≫ r)) ⊗≫ r ◁ (p.hom ≫ p.inv) ▷ r ⊗≫
            ((r ≫ l) ◁ j.hom ≫ adj.counit ▷ r') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ j.inv ⊗≫ rightZigzag adj.unit adj.counit ⊗≫ j.hom ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id, whisker_exchange, whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (j.inv ≫ j.hom) ⊗≫ 𝟙 _ := by rw [adj.right_triangle]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory

end Bicategory

section Presentation

open MonoidalCategory

variable {k : Type w} [Field k]

set_option backward.isDefEq.respectTransparency false in
/-- Every object of a bimodule category over `Vect` on both sides is, up to isomorphism, the
image of the one-dimensional space under a bimodule functor. -/
theorem exists_bimoduleFunctor_unit_iso
    (Q : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k)) (q : Q.carrier) :
    ∃ χ : FinBimodCat.regular (FinTensorCat.vect k) ⟶ Q,
      Nonempty (χ.toFunctor.obj (𝟙_ (FinTensorCat.vect k).carrier) ≅ q) := by
  let R := FinBimodCat.regular (FinTensorCat.vect k)
  let : MonoidalLeftAction (FGModuleCat.{w} k) Q.carrier := Q.leftAction
  let : MonoidalRightAction (FGModuleCat.{w} k) Q.carrier := Q.rightAction
  let : BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) Q.carrier := Q.bimodule
  let : MonoidalLeftAction (FGModuleCat.{w} k) R.carrier := R.leftAction
  let : MonoidalRightAction (FGModuleCat.{w} k) R.carrier := R.rightAction
  let : BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) R.carrier := R.bimodule
  obtain ⟨χ, hχ⟩ := FiniteModules.exists_bimoduleFunctor_of_isRightExactLinear
    (M := R.carrier) (N := Q.carrier)
    (FinBimodCat.regular (FinTensorCat.vect k)).leftAction_bilinear Q.leftAction_bilinear
    (FinBimodCat.regular (FinTensorCat.vect k)).rightAction_bilinear Q.rightAction_bilinear
    (Q.leftAction_bilinear.2 q)
  refine ⟨χ, ⟨?_⟩⟩
  exact eqToIso (congrArg (fun F => F.obj (𝟙_ (FinTensorCat.vect k).carrier)) hχ) ≪≫
    λₗ[(FinTensorCat.vect k).carrier] q

variable [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} (P : TCPresentation k A)
  {E : FinTensorCat.{w, w, w + 1} k}

variable {B : Type u} [Bicategory.{v} B] {a b : B}
  (Φ : hoCat (oneHom (A.obj (1 : ℕ)) (P.obj (FinTensorCat.vect k)) (P.obj E)) ⥤ (a ⟶ b))
  (Φ' : hoCat (oneHom (A.obj (1 : ℕ)) (P.obj E) (P.obj (FinTensorCat.vect k))) ⥤ (b ⟶ a))
  (Φ₀ : hoCat (oneHom (A.obj (1 : ℕ)) (P.obj (FinTensorCat.vect k))
    (P.obj (FinTensorCat.vect k))) ⥤ (a ⟶ a))
  [Φ.Full] [Φ'.Full] [Φ₀.Full] [Φ₀.Faithful]
  (ι : Φ₀.obj (hoCat.mk ((A.obj (1 : ℕ)).idHom (P.obj (FinTensorCat.vect k)))) ≅ 𝟙 a)
  (θ : ∀ t : hoCat ((A.obj (1 : ℕ)).compSpace (P.obj (FinTensorCat.vect k)) (P.obj E)
      (P.obj (FinTensorCat.vect k))),
    Φ.obj ((hoCat.map ((A.obj (1 : ℕ)).compFirst _ _ _)).obj t) ≫
        Φ'.obj ((hoCat.map ((A.obj (1 : ℕ)).compSecond _ _ _)).obj t) ≅
      Φ₀.obj ((hoCat.map ((A.obj (1 : ℕ)).compComposite _ _ _)).obj t))
  (hθ : ∀ {t t' : hoCat ((A.obj (1 : ℕ)).compSpace (P.obj (FinTensorCat.vect k)) (P.obj E)
      (P.obj (FinTensorCat.vect k)))} (m : t ⟶ t'),
    Φ.map ((hoCat.map ((A.obj (1 : ℕ)).compFirst _ _ _)).map m) ▷ _ ≫
        _ ◁ Φ'.map ((hoCat.map ((A.obj (1 : ℕ)).compSecond _ _ _)).map m) ≫ (θ t').hom =
      (θ t).hom ≫ Φ₀.map ((hoCat.map ((A.obj (1 : ℕ)).compComposite _ _ _)).map m))

include ι hθ in
/-- An adjunction between two labelled 1-morphisms gives a composite of their bimodule categories
and a bimodule functor into it, carried to the unit, whose value at the one-dimensional space is
universal on both sides. -/
theorem exists_isUniversal_of_adjunction {L : FinBimodCat k (FinTensorCat.vect k) E}
    {M : FinBimodCat k E (FinTensorCat.vect k)}
    (adj : Bicategory.Adjunction (Φ.obj (hoCat.mk (P.one L))) (Φ'.obj (hoCat.mk (P.one M)))) :
    ∃ (GF : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k)) (c : Composite L M GF)
      (η : FinBimodCat.regular (FinTensorCat.vect k) ⟶ GF)
      (i : Φ₀.obj (hoCat.mk (P.one (FinBimodCat.regular (FinTensorCat.vect k)))) ≅ 𝟙 a)
      (e : Φ.obj (hoCat.mk (P.one L)) ≫ Φ'.obj (hoCat.mk (P.one M)) ≅
        Φ₀.obj (hoCat.mk (P.one GF))),
      Φ₀.map (twoClass P η) = i.hom ≫ adj.unit ≫ e.hom ∧
        IsUniversalRight c (η.toFunctor.obj (𝟙_ (FinTensorCat.vect k).carrier)) ∧
        IsUniversalLeft c (η.toFunctor.obj (𝟙_ (FinTensorCat.vect k).carrier)) := by
  obtain ⟨GF, ⟨c⟩⟩ := exists_composite L M
  obtain ⟨r⟩ := nonempty_iso_regular P (FinTensorCat.vect k)
  let i := Φ₀.mapIso r ≪≫ ι
  obtain ⟨t, ht, -⟩ := P.composition (FinTensorCat.vect k) E (FinTensorCat.vect k)
  obtain ⟨e, he⟩ := exists_compIso_of_isNaturalCompositeAt ht Φ Φ' Φ₀ θ hθ
  obtain ⟨η, hη⟩ :=
    exists_twoClass_eq P (Φ₀.preimage (i.hom ≫ adj.unit ≫ (e ⟨L, M, GF, c⟩).hom))
  have hη' : Φ₀.map (twoClass P η) = i.hom ≫ adj.unit ≫ (e ⟨L, M, GF, c⟩).hom := by
    rw [hη, Functor.map_preimage]
  have induced : ∀ {N : FinBimodCat k (FinTensorCat.vect k) E}
      {K : FinBimodCat k E (FinTensorCat.vect k)}
      {Q : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k)}
      (d : Composite N K Q) (f : L ⟶ N) (g : M ⟶ K),
      ∃ H : GF ⟶ Q, c.IsInduced d f g H ∧
        Φ₀.map (twoClass P (η ≫ H)) = i.hom ≫ adj.unit ≫
          Φ.map (twoClass P f) ▷ _ ≫ _ ◁ Φ'.map (twoClass P g) ≫ (e ⟨N, K, Q, d⟩).hom := by
    intro N K Q d f g
    obtain ⟨H, hH⟩ := c.isRelativeDeligneProduct.exists_isInducedFunctor
      Q.isFiniteAbelian.abelian c.isBimoduleBalanced d.isBimoduleBalanced
      (fun x => GF.leftAction_bilinear.1 x) (fun x => GF.rightAction_bilinear.1 x)
      (fun x => Q.leftAction_bilinear.1 x) (fun x => Q.rightAction_bilinear.1 x) f g
    refine ⟨H, hH, ?_⟩
    rw [twoClass_comp, Functor.map_comp, hη']
    simp only [Category.assoc]
    exact congrArg (fun m => i.hom ≫ adj.unit ≫ m)
      (he (τ := ⟨L, M, GF, c⟩) (τ' := ⟨N, K, Q, d⟩) ⟨(f, g, H), hH⟩).symm
  have conclude : ∀ {Q : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k)}
      {h h' : FinBimodCat.regular (FinTensorCat.vect k) ⟶ Q},
      Φ₀.map (twoClass P h) = Φ₀.map (twoClass P h') →
        Nonempty (h.toFunctor.obj (𝟙_ (FinTensorCat.vect k).carrier) ≅
          h'.toFunctor.obj (𝟙_ (FinTensorCat.vect k).carrier)) := by
    intro Q h h' hh
    obtain ⟨iso⟩ := (twoClass_eq_iff P).1 (Φ₀.map_injective hh)
    exact ⟨⟨iso.hom.1.app _, iso.inv.1.app _,
      congrArg (fun m => m.1.app (𝟙_ (FinTensorCat.vect k).carrier)) iso.hom_inv_id,
      congrArg (fun m => m.1.app (𝟙_ (FinTensorCat.vect k).carrier)) iso.inv_hom_id⟩⟩
  refine ⟨GF, c, η, i, _, hη', fun N Q d q => ?_, fun K Q d q => ?_⟩
  · obtain ⟨χ, ⟨j⟩⟩ := exists_bimoduleFunctor_unit_iso Q q
    obtain ⟨φ, hφ⟩ := exists_unit_comp_whiskerRight adj
      (i.inv ≫ Φ₀.map (twoClass P χ) ≫ (e ⟨N, M, Q, d⟩).inv)
    obtain ⟨f, hf⟩ := exists_twoClass_eq P (Φ.preimage φ)
    obtain ⟨H, hH, hmap⟩ := induced d f (𝟙 M)
    obtain ⟨j'⟩ : Nonempty ((η ≫ H).toFunctor.obj (𝟙_ (FinTensorCat.vect k).carrier) ≅
        χ.toFunctor.obj (𝟙_ (FinTensorCat.vect k).carrier)) := by
      refine conclude (hmap.trans ?_)
      rw [hf, Functor.map_preimage, twoClass_id, Φ'.map_id, Bicategory.whiskerLeft_id,
        Category.id_comp, reassoc_of% hφ]
      simp
    exact ⟨f, H, hH, ⟨j' ≪≫ j⟩⟩
  · obtain ⟨χ, ⟨j⟩⟩ := exists_bimoduleFunctor_unit_iso Q q
    obtain ⟨φ, hφ⟩ := exists_unit_comp_whiskerLeft adj
      (i.inv ≫ Φ₀.map (twoClass P χ) ≫ (e ⟨L, K, Q, d⟩).inv)
    obtain ⟨g, hg⟩ := exists_twoClass_eq P (Φ'.preimage φ)
    obtain ⟨H, hH, hmap⟩ := induced d (𝟙 L) g
    obtain ⟨j'⟩ : Nonempty ((η ≫ H).toFunctor.obj (𝟙_ (FinTensorCat.vect k).carrier) ≅
        χ.toFunctor.obj (𝟙_ (FinTensorCat.vect k).carrier)) := by
      refine conclude (hmap.trans ?_)
      rw [hg, Functor.map_preimage, twoClass_id, Φ.map_id, Bicategory.id_whiskerRight,
        Category.id_comp, reassoc_of% hφ]
      simp
    exact ⟨g, H, hH, ⟨j' ≪≫ j⟩⟩

include ι hθ in
/-- An adjunction whose right adjoint is isomorphic to a labelled 1-morphism gives a universal
object, when every 1-morphism in its direction is isomorphic to a labelled one. -/
theorem exists_isUniversal_of_adjunction_iso [Φ.EssSurj] {f : a ⟶ b} {g : b ⟶ a}
    (adj : Bicategory.Adjunction f g) {M : FinBimodCat k E (FinTensorCat.vect k)}
    (j : g ≅ Φ'.obj (hoCat.mk (P.one M))) :
    ∃ (L : FinBimodCat k (FinTensorCat.vect k) E)
      (GF : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k)) (c : Composite L M GF)
      (η : FinBimodCat.regular (FinTensorCat.vect k) ⟶ GF)
      (i : Φ₀.obj (hoCat.mk (P.one (FinBimodCat.regular (FinTensorCat.vect k)))) ≅ 𝟙 a)
      (e : f ≫ g ≅ Φ₀.obj (hoCat.mk (P.one GF))),
      Φ₀.map (twoClass P η) = i.hom ≫ adj.unit ≫ e.hom ∧
        IsUniversalRight c (η.toFunctor.obj (𝟙_ (FinTensorCat.vect k).carrier)) ∧
        IsUniversalLeft c (η.toFunctor.obj (𝟙_ (FinTensorCat.vect k).carrier)) := by
  obtain ⟨L, ⟨l⟩⟩ := exists_iso_one P (Φ.objPreimage f)
  let p : f ≅ Φ.obj (hoCat.mk (P.one L)) := (Φ.objObjPreimageIso f).symm ≪≫ Φ.mapIso l.symm
  obtain ⟨adj', hadj⟩ := exists_adjunction_of_iso adj p j
  obtain ⟨GF, c, η, i, e, h⟩ := exists_isUniversal_of_adjunction P Φ Φ' Φ₀ ι θ hθ adj'
  exact ⟨L, GF, c, η, i, whiskerRightIso p g ≪≫ whiskerLeftIso _ j ≪≫ e,
    h.1.trans (by simp [hadj]), h.2⟩

end Presentation

end FusionFieldTheory

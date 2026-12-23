/-
A family of endomorphisms that commutes with the bimodule categories of functors and has
generators on both sides consists of invertible bimodule categories.
-/
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.CoreInverse
import Canon.Lemmas.BraidedDualizability.FreeBimodule
import Canon.Lemmas.BraidedDualizability.FreeTest
import Canon.Lemmas.BraidedDualizability.InvertibleObjects
import Canon.Lemmas.PrTensor.EquivalenceEnoughProjectives
import Canon.Lemmas.PrTensor.UnitFunctor

/-!
# Invertibility of natural endomorphisms

Let `η C` be an endomorphism bimodule category of every tensor category `C` that commutes up to
equivalence with the bimodule categories of functors and has a generator on either side. Its
type `φ` is the identity on objects of `Vect` and so on the letters of a free test category;
hence it is a conjugation on every small family of objects of every `C`. This makes the object
that relates the two generators invertible, and so `η C` is invertible.

* `BraidedDualizability.TensBridge.CommutesWithFunctors`: the commutation.
* `BraidedDualizability.TensBridge.exists_inverse_of_commutesWithFunctors`: the invertibility.
-/

namespace BraidedDualizability.TensBridge

open CategoryTheory MonoidalCategory PrTensor TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]

/-- A cocontinuous linear endofunctor of vector spaces that keeps the line is isomorphic to the
identity functor. -/
theorem nonempty_iso_id_of_unit (G : (BrTensCat.vect k).toTensCat.carrier ⥤
      (BrTensCat.vect k).toTensCat.carrier) (hG : IsCocontinuousLinear k G)
    (e : G.obj (𝟙_ _) ≅ 𝟙_ (BrTensCat.vect k).toTensCat.carrier) :
    Nonempty (G ≅ 𝟭 _) := by
  let G' : ModuleCat.{u} k ⥤ ModuleCat.{u} k := G
  have : G'.Additive := hG.1
  have : G'.Linear k := hG.2.1
  have : Limits.PreservesColimitsOfSize.{u, u} G' := hG.2.2
  obtain ⟨β, hβ⟩ := PrTensorLemmas.exists_natTrans_app_unit G' (𝟭 (ModuleCat.{u} k)) e.hom
  have : IsIso (β.app (ModuleCat.of k k)) := by
    rw [hβ]
    exact ⟨⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩
  have := PrTensorLemmas.isIso_of_isIso_app_unit k (ModuleCat.{u} k) G' (𝟭 _) β
  exact ⟨@asIso _ _ _ _ β this⟩

/-- For every cocontinuous linear monoidal functor `F : A ⟶ B`, the composite of `η A` with
the bimodule category of `F` is equivalent to that of the bimodule category of `F` with
`η B`. -/
def CommutesWithFunctors (η : ∀ C : TensCat k, BimodCatB C C) : Prop :=
  ∀ (A B : TensCat k) (F : A.carrier ⥤ B.carrier) (_ : F.Monoidal)
    (hF : IsCocontinuousLinear k F),
    ∃ Q Q' : BimodCatB A B,
      Nonempty (BimodCatB.Composite (η A) (restrictLeft F hF (BimodCatB.regular B)) Q) ∧
      Nonempty (BimodCatB.Composite (restrictLeft F hF (BimodCatB.regular B)) (η B) Q') ∧
      Nonempty (Bicategory.Equivalence Q Q')

variable {η : ∀ C : TensCat k, BimodCatB C C}

/-- The types of a commuting family intertwine every functor up to a conjugation. -/
theorem CommutesWithFunctors.exists_conjugation (hη : CommutesWithFunctors η) {A B : TensCat k}
    {a : (η A).carrier} {φ : A.carrier → A.carrier} (hA : IsFreeOfType (η A) a φ)
    {b : (η B).carrier} {ψ : B.carrier → B.carrier} (hB : IsFreeOfType (η B) b ψ)
    (F : A.carrier ⥤ B.carrier) [F.Monoidal] (hF : IsCocontinuousLinear k F) :
    ∃ v : B.carrier, IsUnit (toSkeleton v) ∧
      ∀ x, Nonempty (ψ (F.obj x) ⊗ v ≅ v ⊗ F.obj (φ x)) := by
  obtain ⟨Q, Q', ⟨c⟩, ⟨c'⟩, ⟨e⟩⟩ := hη A B F ‹_› hF
  have hD : IsFreeOfType (restrictLeft F hF (BimodCatB.regular B)) (𝟙_ B.carrier) F.obj :=
    ⟨(isFreeOfType_regular B).generator, fun x => ⟨ρ_ (F.obj x) ≪≫ (λ_ (F.obj x)).symm⟩⟩
  have := PrTensorLemmas.isEquivalence_bimodCatB e
  exact (hD.composite hB c').exists_conjugation ((hA.composite hD c).map e.hom)

/-- An invertible object acts on the right of a module category by an equivalence. -/
theorem isEquivalence_actionRight {C D : TensCat k} (M : BimodCatB C D) {x y : D.carrier}
    (e₁ : x ⊗ y ≅ 𝟙_ D.carrier) (e₂ : y ⊗ x ≅ 𝟙_ D.carrier) :
    (MonoidalRightAction.actionRight M.carrier x).IsEquivalence :=
  let A := MonoidalRightAction.curriedAction D.carrier M.carrier
  (CategoryTheory.Equivalence.mk (A.obj x) (A.obj y)
    (NatIso.ofComponents (fun m => (ρᵣ m).symm ≪≫ (A.mapIso e₁.symm).app m ≪≫ αᵣ m x y)
      fun {m m'} f => by
        change f ≫ (ρᵣ m').inv ≫ m' ⊴ᵣ e₁.inv ≫ (αᵣ m' x y).hom =
          ((ρᵣ m).inv ≫ m ⊴ᵣ e₁.inv ≫ (αᵣ m x y).hom) ≫ (f ⊵ᵣ x) ⊵ᵣ y
        rw [← MonoidalRightAction.actionUnitIso_inv_naturality_assoc,
          ← MonoidalRightAction.action_exchange_assoc]
        simp)
    (NatIso.ofComponents (fun m => (αᵣ m y x).symm ≪≫ (A.mapIso e₂).app m ≪≫ ρᵣ m)
      fun {m m'} f => by
        change (f ⊵ᵣ y) ⊵ᵣ x ≫ (αᵣ m' y x).inv ≫ m' ⊴ᵣ e₂.hom ≫ (ρᵣ m').hom =
          ((αᵣ m y x).inv ≫ m ⊴ᵣ e₂.hom ≫ (ρᵣ m).hom) ≫ f
        simp only [Category.assoc, MonoidalRightAction.actionUnitIso_hom_naturality,
          MonoidalRightAction.action_exchange_assoc]
        simp)).isEquivalence_functor

/-- A family that commutes with functors and has a right and a left generator everywhere
consists of invertible bimodule categories. -/
theorem exists_inverse_of_commutesWithFunctors (hη : CommutesWithFunctors η)
    (hright : ∀ C : TensCat k, ∃ g : (η C).carrier,
      ((MonoidalRightAction.curriedAction C.carrier (η C).carrier).flip.obj g).IsEquivalence)
    (hleft : ∀ C : TensCat k, ∃ h : (η C).carrier,
      ((MonoidalLeftAction.curriedAction C.carrier (η C).carrier).flip.obj h).IsEquivalence)
    (C : TensCat k) :
    ∃ (M N Q Q' : BimodCatB C C),
      Nonempty (Bicategory.Equivalence M (η C)) ∧
      Nonempty (BimodCatB.Composite M N Q) ∧ Nonempty (BimodCatB.Composite N M Q') ∧
      Nonempty (Bicategory.Equivalence Q (BimodCatB.regular C)) ∧
      Nonempty (Bicategory.Equivalence Q' (BimodCatB.regular C)) := by
  -- the type of the right generator, as a monoidal functor
  have htype : ∀ D : TensCat k, ∃ (g : (η D).carrier) (φ : D.carrier ⥤ D.carrier)
      (_ : φ.Monoidal), IsCocontinuousLinear k φ ∧ IsFreeOfType (η D) g φ.obj := by
    intro D
    obtain ⟨g, hg⟩ := hright D
    obtain ⟨φ, hm, hφ, -, ⟨i⟩⟩ := exists_equivalence_restrictLeft_regular (M := η D) (g := g)
    exact ⟨g, φ, hm, hφ, hg, fun a => ⟨(i.app a).symm⟩⟩
  obtain ⟨g, φ, _, hφ, hg⟩ := htype C
  have := hg.generator
  obtain ⟨h, hh⟩ := hleft C
  let L := (MonoidalLeftAction.curriedAction C.carrier (η C).carrier).flip.obj h
  obtain ⟨x₀, ⟨ex⟩⟩ := hg.surjective h
  have hslide : ∀ a, Nonempty (a ⊙ₗ h ≅ g ⊙ᵣ (φ.obj a ⊗ x₀)) := fun a => by
    obtain ⟨ea⟩ := hg.left_iso a
    exact ⟨(MonoidalLeftAction.actionLeft (η C).carrier a).mapIso ex.symm ≪≫
      (BimoduleCategory.middleAssocIso a g x₀).symm ≪≫
      (MonoidalRightAction.actionRight (η C).carrier x₀).mapIso ea ≪≫
      (αᵣ g (φ.obj a) x₀).symm⟩
  have hinj : ∀ a b, Nonempty (φ.obj a ⊗ x₀ ≅ φ.obj b ⊗ x₀) → Nonempty (a ≅ b) := by
    rintro a b ⟨e⟩
    obtain ⟨ea⟩ := hslide a
    obtain ⟨eb⟩ := hslide b
    exact ⟨L.preimageIso (ea ≪≫
      ((MonoidalRightAction.curriedAction C.carrier (η C).carrier).flip.obj g).mapIso e ≪≫
      eb.symm)⟩
  have hc₁ : Nonempty (φ.obj (L.objPreimage g) ⊗ x₀ ≅ 𝟙_ C.carrier) := by
    obtain ⟨e⟩ := hslide (L.objPreimage g)
    exact hg.cancel (e.symm ≪≫ L.objObjPreimageIso g ≪≫ (ρᵣ g).symm)
  -- on a small family the type is a conjugation
  have hconj : ∀ (S : Type u) (s : S → C.carrier), ∃ v : C.carrier,
      IsUnit (toSkeleton v) ∧ ∀ i, Nonempty (φ.obj (s i) ⊗ v ≅ v ⊗ s i) := by
    intro S s
    obtain ⟨X, pt, huniv, hdet⟩ := exists_freeTest k S
    obtain ⟨gX, φX, _, -, hX⟩ := htype X
    obtain ⟨gV, φV, _, hφV, hV⟩ := htype (BrTensCat.vect k).toTensCat
    obtain ⟨iV⟩ := nonempty_iso_id_of_unit φV hφV (Functor.Monoidal.εIso φV).symm
    have hpt : ∀ i, Nonempty (φX.obj (pt i) ≅ pt i) := fun i => hdet _ i fun G _ hG => by
      obtain ⟨v, ⟨v', hv'⟩, hv⟩ := hη.exists_conjugation hX hV G hG
      obtain ⟨e⟩ := hv (pt i)
      have e' : v ⊗ G.obj (pt i) ≅ v ⊗ G.obj (φX.obj (pt i)) :=
        @BraidedCategory.braiding (ModuleCat.{u} k) _ _ _ v (G.obj (pt i)) ≪≫
          whiskerRightIso (iV.app (G.obj (pt i))).symm v ≪≫ e
      have h' := congr_toSkeleton_of_iso e'
      rw [Skeleton.toSkeleton_tensorObj, Skeleton.toSkeleton_tensorObj, ← hv'] at h'
      exact ⟨Skeleton.isoOfEq ((Units.mul_right_inj v').1 h').symm⟩
    obtain ⟨F, _, hF, hFs⟩ := huniv C s
    obtain ⟨v, hv, hv'⟩ := hη.exists_conjugation hX hg F hF
    refine ⟨v, hv, fun i => ?_⟩
    obtain ⟨e⟩ := hv' (pt i)
    obtain ⟨ep⟩ := hpt i
    obtain ⟨es⟩ := hFs i
    obtain ⟨e₁⟩ := hg.map_iso es
    exact ⟨whiskerRightIso e₁.symm v ≪≫ e ≪≫ whiskerLeftIso v (F.mapIso ep ≪≫ es)⟩
  obtain ⟨y, ⟨exy⟩, ⟨eyx⟩⟩ := exists_inverse_of_small_conjugation C φ.obj
    (fun _ _ e => e.map φ.mapIso) ⟨(Functor.Monoidal.εIso φ).symm⟩
    (fun a b => ⟨(Functor.Monoidal.μIso φ a b).symm⟩) x₀ _ hinj hc₁ hconj
  -- the right generator generates on the left too
  let ey : h ⊙ᵣ y ≅ g := (MonoidalRightAction.actionRight (η C).carrier y).mapIso ex.symm ≪≫
    (αᵣ g x₀ y).symm ≪≫
      ((MonoidalRightAction.curriedAction C.carrier (η C).carrier).flip.obj g).mapIso exy ≪≫ ρᵣ g
  let i : L ⋙ MonoidalRightAction.actionRight (η C).carrier y ≅
      (MonoidalLeftAction.curriedAction C.carrier (η C).carrier).flip.obj g :=
    NatIso.ofComponents (fun a => BimoduleCategory.middleAssocIso a h y ≪≫
      (MonoidalLeftAction.actionLeft (η C).carrier a).mapIso ey) fun {a b} f => by
      change (f ⊵ₗ h) ⊵ᵣ y ≫ (BimoduleCategory.middleAssocIso b h y).hom ≫ b ⊴ₗ ey.hom =
        ((BimoduleCategory.middleAssocIso a h y).hom ≫ a ⊴ₗ ey.hom) ≫ f ⊵ₗ g
      rw [middle_naturality_left_assoc, Category.assoc, MonoidalLeftAction.action_exchange]
  have := isEquivalence_actionRight (η C) eyx exy
  have := Functor.isEquivalence_of_iso i
  exact exists_inverse_of_generators (η C) g

end BraidedDualizability.TensBridge

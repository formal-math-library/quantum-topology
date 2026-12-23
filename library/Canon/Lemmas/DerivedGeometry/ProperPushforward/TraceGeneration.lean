import Canon.Lemmas.DerivedGeometry.ProperPushforward.PairingEverywhere

/-!
# A trace that represents on compact generators represents everywhere

Let `p'` be an exact functor that preserves coproducts, `Y` an object and `tr : p' Y ⟶ I` a map.
If `f ↦ p' f ≫ tr` is bijective on the shifts of compact objects that detect zero objects, it is
bijective on every object.  For `X` smooth and proper and `T = X × X` the compact objects are the
exterior products of compact generators.

## Main results

* `ProperPushforward.bijective_trace_of_generators`: the statement.
* `ProperPushforward.bijective_trace_of_equivalence`: transport along equivalences.
-/

universe w

open CategoryTheory Limits Pretriangulated
open CategoryTheory.Triangulated
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

namespace ProperPushforward

variable {T Q : Type*} [Category* T] [Category* Q] [Preadditive T] [Preadditive Q]
  [HasShift T ℤ] [HasZeroObject T] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  [CategoryTheory.IsTriangulated T]
  [HasShift Q ℤ] [HasZeroObject Q] [∀ n : ℤ, (shiftFunctor Q n).Additive] [Pretriangulated Q]

/-- **A trace bijective on compact generators is bijective everywhere.** -/
theorem bijective_trace_of_generators [HasCoproducts.{w} T] [LocallySmall.{w} T] {p' : T ⥤ Q}
    [p'.Additive] [p'.CommShift ℤ] [p'.IsTriangulated]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) p'] {Y : T} {I : Q}
    (tr : p'.obj Y ⟶ I) {κ : Type w} (G : κ → T)
    (hG : ∀ i (n : ℤ), factorsFiniteSums.{w} T ((G i)⟦n⟧))
    (hdet : ∀ a, (∀ i (n : ℤ) (f : (G i)⟦n⟧ ⟶ a), f = 0) → IsZero a)
    (hbox : ∀ i (n : ℤ), Function.Bijective fun f : (G i)⟦n⟧ ⟶ Y => p'.map f ≫ tr) (M : T) :
    Function.Bijective fun f : M ⟶ Y => p'.map f ≫ tr := by
  have key : ∀ M, (fun f : M ⟶ (𝟭 T).obj Y => p'.map f ≫ tr) =
      pairing (R := ℤ) (q := 𝟭 T) (r := 𝟭 Q) (Iso.refl p') tr M := fun M => by
    funext f
    exact congrArg (p'.map f ≫ ·) (Category.id_comp tr).symm
  have : ∀ J : Type w, PreservesColimitsOfShape (Discrete J) (𝟭 T) := fun J => inferInstance
  refine (congrArg Function.Bijective (key M)).mpr ?_
  exact bijective_pairing_of_generators (R := ℤ) (q := 𝟭 T) (r := 𝟭 Q) (Iso.refl p') tr
    (q' := 𝟭 T) Adjunction.id (fun _ h => h) G hG hdet
    (fun i n => (congrArg Function.Bijective (key ((G i)⟦n⟧))).mp (hbox i n)) M

section Transport

variable {T₀ Q₀ T₁ Q₁ : Type*} [Category* T₀] [Category* Q₀] [Category* T₁] [Category* Q₁]
  (L : T₀ ⥤ T₁) [L.IsEquivalence] (L' : Q₀ ⥤ Q₁) [L'.IsEquivalence]
  {p₀ : T₀ ⥤ Q₀} {p₁ : T₁ ⥤ Q₁} (κ : p₀ ⋙ L' ≅ L ⋙ p₁)

include L' κ in
/-- A trace on the target of an equivalence is bijective everywhere, if every trace on the source
is so as soon as it is bijective on some family and the given one is bijective on its image. -/
theorem bijective_trace_of_equivalence {ι : Type*} (G : ι → T₀)
    (h₀ : ∀ (Y : T₀) (I : Q₀) (tr : p₀.obj Y ⟶ I),
      (∀ i, Function.Bijective fun f : G i ⟶ Y => p₀.map f ≫ tr) →
        ∀ N, Function.Bijective fun f : N ⟶ Y => p₀.map f ≫ tr)
    {Y : T₁} {I : Q₁} (tr : p₁.obj Y ⟶ I)
    (hG : ∀ i, Function.Bijective fun f : L.obj (G i) ⟶ Y => p₁.map f ≫ tr) (N : T₁) :
    Function.Bijective fun f : N ⟶ Y => p₁.map f ≫ tr := by
  let eY : L.obj (L.objPreimage Y) ≅ Y := L.objObjPreimageIso Y
  let eI : L'.obj (L'.objPreimage I) ≅ I := L'.objObjPreimageIso I
  let tr₀ : p₀.obj (L.objPreimage Y) ⟶ L'.objPreimage I :=
    L'.preimage (κ.hom.app _ ≫ p₁.map eY.hom ≫ tr ≫ eI.inv)
  have key : ∀ M : T₀, (Function.Bijective fun f : L.obj M ⟶ Y => p₁.map f ≫ tr) ↔
      Function.Bijective fun g : M ⟶ L.objPreimage Y => p₀.map g ≫ tr₀ := by
    intro M
    let e : (M ⟶ L.objPreimage Y) ≃ (L.obj M ⟶ Y) :=
      (Functor.FullyFaithful.ofFullyFaithful L).homEquiv.trans eY.homToEquiv
    let e' : (p₀.obj M ⟶ L'.objPreimage I) ≃ (p₁.obj (L.obj M) ⟶ I) :=
      (Functor.FullyFaithful.ofFullyFaithful L').homEquiv.trans
        ((κ.app M).homFromEquiv.trans eI.homToEquiv)
    refine (Function.Bijective.of_comp_iff _ e.bijective).symm.trans
      (Iff.trans (iff_of_eq (congrArg Function.Bijective ?_))
        (Function.Bijective.of_comp_iff' e'.bijective _))
    funext g
    simp only [e, e', tr₀, Function.comp_apply, Equiv.trans_apply, Iso.homToEquiv_apply,
      Iso.homFromEquiv_apply, Functor.FullyFaithful.homEquiv_apply, Iso.app_inv,
      Functor.map_comp, Category.assoc, Functor.map_preimage,
      Iso.inv_hom_id, Category.comp_id]
    have h := κ.inv.naturality g
    dsimp only [Functor.comp_obj, Functor.comp_map] at h
    rw [← reassoc_of% h, Iso.inv_hom_id_app_assoc]
  let eN : L.obj (L.objPreimage N) ≅ N := L.objObjPreimageIso N
  have h := (p₁.mapIso eN).homFromEquiv.bijective.comp
    (((key _).2 (h₀ _ _ tr₀ (fun i => (key _).1 (hG i)) (L.objPreimage N))).comp
      eN.homFromEquiv.symm.bijective)
  convert h using 1
  funext f
  simp

end Transport

end ProperPushforward

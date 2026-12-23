/-
Functors that are summands of equivalences.
-/
import Canon.Lemmas.CategoryTheory.Idempotents.EssImage
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Summands of equivalences

Let `Φ` be an additive functor whose source and target are summands of other categories, in the
sense that their identity functors are sums of retracts through these, and let `Φ` respect these
summands. If the functors between the other categories are equivalences, then so is `Φ`, provided
that its source has finite sums and split idempotents.

* `CategoryTheory.Functor.isEquivalence_of_sum_eq_id`
-/

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {A A' : Type*} [Category* A] [Preadditive A] [Category* A'] [Preadditive A'] (Φ : A ⥤ A')
  [Φ.Additive] {I : Type*} [Fintype I] {B B' : I → Type*} [∀ i, Category* (B i)]
  [∀ i, Category* (B' i)]

/-- A functor is an equivalence if it is a summand of equivalences. -/
theorem isEquivalence_of_sum_eq_id [HasFiniteBiproducts A] [IsIdempotentComplete A]
    {Ψ : ∀ i, B i ⥤ B' i} [∀ i, (Ψ i).IsEquivalence]
    {G : ∀ i, A ⥤ B i} {G' : ∀ i, A' ⥤ B' i} {K : ∀ i, B i ⥤ A} {K' : ∀ i, B' i ⥤ A'}
    (γ : ∀ i, G i ⋙ Ψ i ≅ Φ ⋙ G' i) (κ : ∀ i, K i ⋙ Φ ≅ Ψ i ⋙ K' i)
    {s : ∀ i, 𝟭 A ⟶ G i ⋙ K i} {r : ∀ i, G i ⋙ K i ⟶ 𝟭 A} (h : ∑ i, s i ≫ r i = 𝟙 (𝟭 A))
    {s' : ∀ i, 𝟭 A' ⟶ G' i ⋙ K' i} {r' : ∀ i, G' i ⋙ K' i ⟶ 𝟭 A'}
    (h' : ∑ i, s' i ≫ r' i = 𝟙 (𝟭 A'))
    (hs : ∀ i X, Φ.map ((s i).app X) ≫ (κ i).hom.app ((G i).obj X) =
      (s' i).app (Φ.obj X) ≫ (K' i).map ((γ i).inv.app X))
    (hr : ∀ i X, (κ i).inv.app ((G i).obj X) ≫ Φ.map ((r i).app X) =
      (K' i).map ((γ i).hom.app X) ≫ (r' i).app (Φ.obj X)) : Φ.IsEquivalence := by
  have hsum {X Y : A} (θ : X ⟶ Y) :
      ∑ i, (s i).app X ≫ (K i).map ((G i).map θ) ≫ (r i).app Y = θ := by
    have e (i : I) : (s i).app X ≫ (K i).map ((G i).map θ) ≫ (r i).app Y =
        (s i ≫ r i).app X ≫ θ := by
      rw [NatTrans.comp_app, Category.assoc]
      exact congrArg (_ ≫ ·) ((r i).naturality θ)
    simp only [e, ← Preadditive.sum_comp, ← NatTrans.app_sum, h]
    simp
  have : Φ.Faithful := ⟨fun {X Y θ θ'} e => by
    have hG (i : I) : (G i).map θ = (G i).map θ' := (Ψ i).map_injective (by
      rw [← cancel_mono ((γ i).hom.app Y)]
      exact ((γ i).hom.naturality θ).trans ((congrArg (fun t => _ ≫ (G' i).map t) e).trans
        ((γ i).hom.naturality θ').symm))
    rw [← hsum θ, ← hsum θ']
    simp only [hG]⟩
  have : Φ.Full := ⟨fun {X Y} θ => by
    choose t ht using fun i => (Ψ i).map_surjective
      ((γ i).hom.app X ≫ (G' i).map θ ≫ (γ i).inv.app Y)
    refine ⟨∑ i, (s i).app X ≫ (K i).map (t i) ≫ (r i).app Y, ?_⟩
    have e (i : I) : Φ.map ((s i).app X ≫ (K i).map (t i) ≫ (r i).app Y) =
        (s' i ≫ r' i).app (Φ.obj X) ≫ θ := by
      calc _ = (Φ.map ((s i).app X) ≫ (κ i).hom.app ((G i).obj X)) ≫
            (K' i).map ((Ψ i).map (t i)) ≫ (κ i).inv.app _ ≫ Φ.map ((r i).app Y) := by
            have hκ := (κ i).hom.naturality (t i)
            simp only [comp_map] at hκ
            rw [Category.assoc, ← reassoc_of% hκ]
            simp
        _ = (s' i).app (Φ.obj X) ≫ (K' i).map ((G' i).map θ) ≫ (r' i).app (Φ.obj Y) := by
            rw [hs, hr, ht, Category.assoc, ← (K' i).map_comp_assoc, ← (K' i).map_comp_assoc]
            simp
        _ = _ := by
            rw [NatTrans.comp_app, Category.assoc]
            exact congrArg (_ ≫ ·) ((r' i).naturality θ)
    simp only [Φ.map_sum, e, ← Preadditive.sum_comp, ← NatTrans.app_sum, h']
    simp⟩
  refine { essSurj := ⟨fun W => ?_⟩ }
  -- every object is a retract of a sum of values
  let t (i : I) := (Ψ i).objPreimage ((G' i).obj W)
  let e (i : I) : Φ.obj ((K i).obj (t i)) ≅ (K' i).obj ((G' i).obj W) :=
    (κ i).app (t i) ≪≫ (K' i).mapIso ((Ψ i).objObjPreimageIso _)
  let S (i : I) := (K i).obj (t i)
  let a : W ⟶ Φ.obj (⨁ S) := ∑ i, (s' i).app W ≫ (e i).inv ≫ Φ.map (biproduct.ι S i)
  have ha (j : I) : a ≫ Φ.map (biproduct.π S j) = (s' j).app W ≫ (e j).inv := by
    rw [Preadditive.sum_comp, Finset.sum_eq_single j (fun i _ hij => ?_) (by simp)]
    · rw [Category.assoc, Category.assoc, ← Φ.map_comp, biproduct.ι_π_self]
      exact congrArg (_ ≫ ·) ((congrArg _ (Φ.map_id _)).trans (Category.comp_id _))
    · rw [Category.assoc, Category.assoc, ← Φ.map_comp, biproduct.ι_π_ne S hij]
      simp
  refine Φ.essImage_of_retract ⟨a, ∑ i, Φ.map (biproduct.π S i) ≫ (e i).hom ≫ (r' i).app W, ?_⟩
  simpa [Preadditive.comp_sum, reassoc_of% ha, NatTrans.app_sum] using
    congrArg (fun t => t.app W) h'

end CategoryTheory.Functor

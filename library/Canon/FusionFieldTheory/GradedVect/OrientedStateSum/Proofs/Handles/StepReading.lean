/-
The value of a step read along two cuts.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CutValue

/-!
# A step cut twice

A cell cut at two slices is a cut at the first slice whose second side is cut at the second
slice. So with the readings of the three parts it is read as the composite of their bimodule
functors, and a step that keeps the two outer parts is read as its middle part whiskered by
them, by one family of isomorphisms for all steps.

## Main results

* `FusionFieldTheory.Handles.exists_slabReading`: **the value of a step cut twice.**
-/

universe w

open CategoryTheory CategoryTheory.Bicategory Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles

open HigherCat HigherCat.NUpleSimplicialSpace TensorCat

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A) {C D : FinTensorCat.{w, w, w + 1} k}
  {M N N' Q : FinBimodCat k C D} {W : NUpleSimplicialSpace.{w} 2}
  (Φ : oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D) ⟶ W)
  {F G G' H : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{w}}
  {f : F ⟶ W.curry _⦋0⦌} {g : G ⟶ W.curry _⦋0⦌} {g' : G' ⟶ W.curry _⦋0⦌}
  {h : H ⟶ W.curry _⦋0⦌}
  {a : (Functor.const _).obj Δ[0] ⟶ F} {b : (Functor.const _).obj Δ[0] ⟶ G}
  {b' : (Functor.const _).obj Δ[0] ⟶ G'} {c : (Functor.const _).obj Δ[0] ⟶ H}
  (ha : a ≫ f = (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).objPoint (P.one M) ≫
    (curryMap Φ).app (op ⦋0⦌))
  (hb : b ≫ g = (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).objPoint (P.one N) ≫
    (curryMap Φ).app (op ⦋0⦌))
  (hb' : b' ≫ g' = (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).objPoint (P.one N') ≫
    (curryMap Φ).app (op ⦋0⦌))
  (hc : c ≫ h = (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).objPoint (P.one Q) ≫
    (curryMap Φ).app (op ⦋0⦌))
  (kW : ∀ K, SSet.KanComplex (W.obj K)) (hΦ : ∀ K, IsWeakEquivalence (Φ.app K))
  (kF : ∀ K, SSet.KanComplex (F.obj K)) (cF : ∀ K, IsWeakEquivalence (toUnit (F.obj K)))
  (kG : ∀ K, SSet.KanComplex (G.obj K)) (cG : ∀ K, IsWeakEquivalence (toUnit (G.obj K)))
  (kG' : ∀ K, SSet.KanComplex (G'.obj K)) (cG' : ∀ K, IsWeakEquivalence (toUnit (G'.obj K)))
  (kH : ∀ K, SSet.KanComplex (H.obj K)) (cH : ∀ K, IsWeakEquivalence (toUnit (H.obj K)))

include kW hΦ kF cF kG cG kG' cG' kH cH in
/-- **The value of a step cut twice.** A step that is carried by the readings of its outer parts
is the reading of its middle part whiskered by them, naturally in the cut cells. -/
theorem exists_slabReading :
    ∃ E : ∀ (x : hoCat (legsComp f g h)) (y : hoCat (legsComp g g' h)),
        ((hoCat.map (legsSecond f g h)).obj x ≅ (hoCat.map (legsComposite g g' h)).obj y) →
        ∀ (p : M ⟶ N) (d : N ⟶ N') (q : N' ⟶ Q),
          ((legsLabel P Φ ha hb).obj p ≅ (hoCat.map (legsFirst f g h)).obj x) →
          ((legsLabel P Φ hb hb').obj d ≅ (hoCat.map (legsFirst g g' h)).obj y) →
          ((legsLabel P Φ hb' hc).obj q ≅ (hoCat.map (legsSecond g g' h)).obj y) →
            ((legsLabel P Φ ha hc).obj (p ≫ d ≫ q) ≅ (hoCat.map (legsComposite f g h)).obj x),
      ∀ {x x' : hoCat (legsComp f g h)} (u : x ⟶ x') {y y' : hoCat (legsComp g g' h)}
        (v : y ⟶ y')
        (ε : (hoCat.map (legsSecond f g h)).obj x ≅ (hoCat.map (legsComposite g g' h)).obj y)
        (ε' : (hoCat.map (legsSecond f g h)).obj x' ≅ (hoCat.map (legsComposite g g' h)).obj y')
        {p : M ⟶ N} {d d' : N ⟶ N'} {q : N' ⟶ Q}
        (i : (legsLabel P Φ ha hb).obj p ≅ (hoCat.map (legsFirst f g h)).obj x)
        (i' : (legsLabel P Φ ha hb).obj p ≅ (hoCat.map (legsFirst f g h)).obj x')
        (j : (legsLabel P Φ hb hb').obj d ≅ (hoCat.map (legsFirst g g' h)).obj y)
        (j' : (legsLabel P Φ hb hb').obj d' ≅ (hoCat.map (legsFirst g g' h)).obj y')
        (l : (legsLabel P Φ hb' hc).obj q ≅ (hoCat.map (legsSecond g g' h)).obj y)
        (l' : (legsLabel P Φ hb' hc).obj q ≅ (hoCat.map (legsSecond g g' h)).obj y')
        (θ : d ⟶ d'),
        (hoCat.map (legsSecond f g h)).map u ≫ ε'.hom =
          ε.hom ≫ (hoCat.map (legsComposite g g' h)).map v →
        i'.hom = i.hom ≫ (hoCat.map (legsFirst f g h)).map u →
        (legsLabel P Φ hb hb').map θ ≫ j'.hom =
          j.hom ≫ (hoCat.map (legsFirst g g' h)).map v →
        l'.hom = l.hom ≫ (hoCat.map (legsSecond g g' h)).map v →
          (legsLabel P Φ ha hc).map (p ◁ θ ▷ q) ≫ (E x' y' ε' p d' q i' j' l').hom =
            (E x y ε p d q i j l).hom ≫ (hoCat.map (legsComposite f g h)).map u := by
  obtain ⟨e, he⟩ := exists_cutIso P Φ ha hb hc kW hΦ kF cF kG cG kH cH
  obtain ⟨e₂, he₂⟩ := exists_cutIso P Φ hb hb' hc kW hΦ kG cG kG' cG' kH cH
  refine ⟨fun x y ε p d q i j l => e x p (d ≫ q) i (e₂ y d q j l ≪≫ ε.symm), ?_⟩
  intro x x' u y y' v ε ε' p d d' q i i' j j' l l' θ hε hi hj hl
  have h₂ : (legsLabel P Φ hb hc).map (θ ▷ q) ≫ (e₂ y' d' q j' l' ≪≫ ε'.symm).hom =
      (e₂ y d q j l ≪≫ ε.symm).hom ≫ (hoCat.map (legsSecond f g h)).map u := by
    have n := he₂ v j l j' l' θ (𝟙 q) hj
      (by rw [CategoryTheory.Functor.map_id, Category.id_comp]; exact hl)
    rw [Bicategory.whiskerLeft_id, Category.comp_id] at n
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, reassoc_of% n]
    refine congrArg (_ ≫ ·) ((Iso.inv_comp_eq _).2 ?_).symm
    rw [← Category.assoc, Iso.eq_comp_inv, hε]
  have n := he u i (e₂ y d q j l ≪≫ ε.symm) i' (e₂ y' d' q j' l' ≪≫ ε'.symm) (𝟙 p) (θ ▷ q)
    (by rw [CategoryTheory.Functor.map_id, Category.id_comp]; exact hi) h₂
  rw [Bicategory.id_whiskerRight, Category.id_comp] at n
  exact n

end FusionFieldTheory.Handles

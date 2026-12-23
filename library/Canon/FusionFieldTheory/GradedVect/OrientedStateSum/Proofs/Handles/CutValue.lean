/-
The value of a cut cell as a whiskered bimodule transformation.
-/
import Canon.FusionFieldTheory.Framed.Proofs.LabelsComposition
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CutLegs

/-!
# The value of a cut cell

Let the space of 1-morphisms of a presentation be mapped by a weak equivalence to a space `W`,
and let three bimodule categories lie on contractible legs.  Then the arrows of `W` between two
legs are the bimodule functors, and in the triangles on the three legs the long side is, naturally,
the composite of the two short ones.  So a cell cut along a slice acts on the long side by the
whiskering of the transformations of its two parts, and a surface cut along circles has as value
the composite of the values of the parts.

## Main definitions

* `FusionFieldTheory.Handles.legsLabel`: the bimodule functors as arrows between legs.

## Main results

* `FusionFieldTheory.Handles.isEquivalence_legsLabel`: they are all of them.
* `FusionFieldTheory.Handles.exists_cutIso`: **the value at a cut**, naturally.
-/

universe w

open CategoryTheory CategoryTheory.Bicategory Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles

open HigherCat HigherCat.NUpleSimplicialSpace TensorCat

/-- In a square of functors, isomorphisms lifted along the fully faithful leg are natural where
the given ones are. -/
theorem preimageIso_natural {V U Y Y' : Type*} [Category* V] [Category* U] [Category* Y]
    [Category* Y'] {Ψ : V ⥤ U} {F : U ⥤ Y'} {F₀ : V ⥤ Y} {T : Y ⥤ Y'} [T.Full] [T.Faithful]
    (κ : Ψ ⋙ F ≅ F₀ ⋙ T) {x x' : U} {z z' : V} (ξ : Ψ.obj z ≅ x) (ξ' : Ψ.obj z' ≅ x')
    {u : x ⟶ x'} {v : z ⟶ z'} (hv : Ψ.map v = ξ.hom ≫ u ≫ ξ'.inv) {y y' : Y}
    (i : T.obj y ≅ F.obj x) (i' : T.obj y' ≅ F.obj x') {t : y ⟶ y'}
    (ht : T.map t ≫ i'.hom = i.hom ≫ F.map u) :
    t ≫ (T.preimageIso (i' ≪≫ F.mapIso ξ'.symm ≪≫ κ.app z')).hom =
      (T.preimageIso (i ≪≫ F.mapIso ξ.symm ≪≫ κ.app z)).hom ≫ F₀.map v := by
  refine T.map_injective ?_
  have n := κ.hom.naturality v
  simp only [Functor.comp_map, hv, Functor.map_comp, Category.assoc] at n
  simp only [Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom,
    Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom, Category.assoc]
  rw [reassoc_of% ht, ← n, ← Functor.map_comp_assoc F ξ.inv, Iso.inv_hom_id]
  simp

/-- In a square of functors, a natural family pushed forward stays natural. -/
theorem pushIso_natural {V U Y Y' : Type*} [Category* V] [Category* U] [Category* Y]
    [Category* Y'] {Ψ : V ⥤ U} {F : U ⥤ Y'} {F₀ : V ⥤ Y} {T : Y ⥤ Y'}
    (κ : Ψ ⋙ F ≅ F₀ ⋙ T) {x x' : U} {z z' : V} (ξ : Ψ.obj z ≅ x) (ξ' : Ψ.obj z' ≅ x')
    {u : x ⟶ x'} {v : z ⟶ z'} (hv : Ψ.map v = ξ.hom ≫ u ≫ ξ'.inv) {y y' : Y}
    (s : y ≅ F₀.obj z) (s' : y' ≅ F₀.obj z') {t : y ⟶ y'} (ht : t ≫ s'.hom = s.hom ≫ F₀.map v) :
    T.map t ≫ (T.mapIso s' ≪≫ (κ.app z').symm ≪≫ F.mapIso ξ').hom =
      (T.mapIso s ≪≫ (κ.app z).symm ≪≫ F.mapIso ξ).hom ≫ F.map u := by
  have n := κ.inv.naturality v
  simp only [Functor.comp_map, hv] at n
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv, Category.assoc,
    ← Functor.map_comp_assoc, ht]
  simp [Functor.map_comp, reassoc_of% n]

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A) {C D : FinTensorCat.{w, w, w + 1} k} {M N Q : FinBimodCat k C D}
  {W : NUpleSimplicialSpace.{w} 2} (Φ : oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D) ⟶ W)
  {F G H : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{w}}
  {f : F ⟶ W.curry _⦋0⦌} {g : G ⟶ W.curry _⦋0⦌} {h : H ⟶ W.curry _⦋0⦌}
  {a : (Functor.const _).obj Δ[0] ⟶ F} {b : (Functor.const _).obj Δ[0] ⟶ G}
  {c : (Functor.const _).obj Δ[0] ⟶ H}
  (ha : a ≫ f = (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).objPoint (P.one M) ≫
    (curryMap Φ).app (op ⦋0⦌))
  (hb : b ≫ g = (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).objPoint (P.one N) ≫
    (curryMap Φ).app (op ⦋0⦌))
  (hc : c ≫ h = (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).objPoint (P.one Q) ≫
    (curryMap Φ).app (op ⦋0⦌))

/-- The bimodule functors as arrows between two legs. -/
def legsLabel : (M ⟶ N) ⥤ hoCat (legsHom f g) :=
  threeFunctor P M N ⋙ hoCat.map (toLegsHom Φ ha hb)

variable (kW : ∀ K, SSet.KanComplex (W.obj K)) (hΦ : ∀ K, IsWeakEquivalence (Φ.app K))
  (kF : ∀ K, SSet.KanComplex (F.obj K)) (cF : ∀ K, IsWeakEquivalence (toUnit (F.obj K)))
  (kG : ∀ K, SSet.KanComplex (G.obj K)) (cG : ∀ K, IsWeakEquivalence (toUnit (G.obj K)))
  (kH : ∀ K, SSet.KanComplex (H.obj K)) (cH : ∀ K, IsWeakEquivalence (toUnit (H.obj K)))

include kW hΦ kF cF kG cG in
/-- Arrows between two legs are, up to equivalence, those between the objects on them. -/
theorem isEquivalence_hoCat_map_toLegsHom :
    (hoCat.map (toLegsHom Φ ha hb)).IsEquivalence := by
  have hX := isCompleteNFoldSegal_oneHom P C D
  have hE := isEquivalence_hoCat_map_of_levelwise (toLegsHom Φ ha hb)
    (fun K => kanComplex_homSpace_obj (fun J => hX.2.1 J.unop) _ _ K)
    (kanComplex_legsHom_obj f g kW kF kG)
    (isWeakEquivalence_toLegsHom_app Φ ha hb (fun J => hX.2.1 J.unop) kW hΦ kF cF kG cG)
  exact hE.2 (hE.1.1 (hX.1.homSpace _ _).isSegalSpace_zeroSlice)

include kW hΦ kF cF kG cG in
/-- The arrows between two legs are the bimodule functors. -/
theorem isEquivalence_legsLabel : (legsLabel P Φ ha hb).IsEquivalence := by
  have := isEquivalence_threeFunctor P M N
  have := isEquivalence_hoCat_map_toLegsHom P Φ ha hb kW hΦ kF cF kG cG
  exact Functor.isEquivalence_trans (threeFunctor P M N) (hoCat.map (toLegsHom Φ ha hb))

include kW hΦ kF cF kG cG kH cH in
/-- Triangles on three legs are, up to equivalence, the composition witnesses between the objects
on them. -/
theorem isEquivalence_hoCat_map_toLegsComp :
    (hoCat.map (toLegsComp Φ ha hb hc)).IsEquivalence := by
  have hX := isCompleteNFoldSegal_oneHom P C D
  have hE := isEquivalence_hoCat_map_of_levelwise (toLegsComp Φ ha hb hc)
    (kanComplex_compSpace_obj (fun J => hX.2.1 J.unop) _ _ _)
    (kanComplex_legsComp_obj f g h kW kF kG kH)
    (isWeakEquivalence_toLegsComp_app Φ ha hb hc (fun J => hX.2.1 J.unop) kW hΦ kF cF kG cG kH
      cH)
  exact hE.2 (hE.1.1 (hX.1.compSpace _ _ _).isSegalSpace_zeroSlice)

include kW hΦ kF cF kG cG kH cH in
/-- **The value at a cut.** When the sides of a triangle on three legs are read as bimodule
functors, its long side is their composite, and a map of such triangles acts on it by the
whiskering of the transformations of the two short sides. -/
theorem exists_cutIso :
    ∃ e : ∀ (x : hoCat (legsComp f g h)) (p : M ⟶ N) (q : N ⟶ Q),
        ((legsLabel P Φ ha hb).obj p ≅ (hoCat.map (legsFirst f g h)).obj x) →
        ((legsLabel P Φ hb hc).obj q ≅ (hoCat.map (legsSecond f g h)).obj x) →
          ((legsLabel P Φ ha hc).obj (p ≫ q) ≅ (hoCat.map (legsComposite f g h)).obj x),
      ∀ {x x' : hoCat (legsComp f g h)} (u : x ⟶ x') {p p' : M ⟶ N} {q q' : N ⟶ Q}
        (i : (legsLabel P Φ ha hb).obj p ≅ (hoCat.map (legsFirst f g h)).obj x)
        (j : (legsLabel P Φ hb hc).obj q ≅ (hoCat.map (legsSecond f g h)).obj x)
        (i' : (legsLabel P Φ ha hb).obj p' ≅ (hoCat.map (legsFirst f g h)).obj x')
        (j' : (legsLabel P Φ hb hc).obj q' ≅ (hoCat.map (legsSecond f g h)).obj x')
        (η : p ⟶ p') (θ : q ⟶ q'),
        (legsLabel P Φ ha hb).map η ≫ i'.hom = i.hom ≫ (hoCat.map (legsFirst f g h)).map u →
        (legsLabel P Φ hb hc).map θ ≫ j'.hom = j.hom ≫ (hoCat.map (legsSecond f g h)).map u →
          (legsLabel P Φ ha hc).map (η ▷ q ≫ p' ◁ θ) ≫ (e x' p' q' i' j').hom =
            (e x p q i j).hom ≫ (hoCat.map (legsComposite f g h)).map u := by
  have := isEquivalence_hoCat_map_toLegsComp P Φ ha hb hc kW hΦ kF cF kG cG kH cH
  have := isEquivalence_hoCat_map_toLegsHom P Φ ha hb kW hΦ kF cF kG cG
  have := isEquivalence_hoCat_map_toLegsHom P Φ hb hc kW hΦ kG cG kH cH
  obtain ⟨e₀, he₀⟩ := exists_compositionFunctor_iso P M N Q
  let Ψ := hoCat.map (toLegsComp Φ ha hb hc)
  let κ₁ : Ψ ⋙ hoCat.map (legsFirst f g h) ≅
      hoCat.map (NUpleSimplicialSpace.compFirst _ (P.one M) (P.one N) (P.one Q)) ⋙
        hoCat.map (toLegsHom Φ ha hb) :=
    eqToIso (by rw [← hoCat.map_comp, ← hoCat.map_comp, toLegsComp_comp_legsFirst])
  let κ₂ : Ψ ⋙ hoCat.map (legsSecond f g h) ≅
      hoCat.map (NUpleSimplicialSpace.compSecond _ (P.one M) (P.one N) (P.one Q)) ⋙
        hoCat.map (toLegsHom Φ hb hc) :=
    eqToIso (by rw [← hoCat.map_comp, ← hoCat.map_comp, toLegsComp_comp_legsSecond])
  let κ₃ : Ψ ⋙ hoCat.map (legsComposite f g h) ≅
      hoCat.map (NUpleSimplicialSpace.compComposite _ (P.one M) (P.one N) (P.one Q)) ⋙
        hoCat.map (toLegsHom Φ ha hc) :=
    eqToIso (by rw [← hoCat.map_comp, ← hoCat.map_comp, toLegsComp_comp_legsComposite])
  let K := Core.compositionFunctor (P.one M) (P.one N) (P.one Q)
    (isCompleteNFoldSegal_oneHom P C D)
  let ε := Core.compositionFunctorIso (P.one M) (P.one N) (P.one Q)
    (isCompleteNFoldSegal_oneHom P C D)
  let ξ := fun x => Ψ.objObjPreimageIso x
  let H₁ := hoCat.map (toLegsHom Φ ha hb)
  let H₂ := hoCat.map (toLegsHom Φ hb hc)
  let i₀ := fun x (p : M ⟶ N) (i : (legsLabel P Φ ha hb).obj p ≅
      (hoCat.map (legsFirst f g h)).obj x) =>
    H₁.preimageIso (i ≪≫ (hoCat.map (legsFirst f g h)).mapIso (ξ x).symm ≪≫ κ₁.app _)
  let j₀ := fun x (q : N ⟶ Q) (j : (legsLabel P Φ hb hc).obj q ≅
      (hoCat.map (legsSecond f g h)).obj x) =>
    H₂.preimageIso (j ≪≫ (hoCat.map (legsSecond f g h)).mapIso (ξ x).symm ≪≫ κ₂.app _)
  refine ⟨fun x p q i j =>
    (hoCat.map (toLegsHom Φ ha hc)).mapIso ((e₀ p q).symm ≪≫
      K.mapIso (Iso.prod (i₀ x p i) (j₀ x q j)) ≪≫ ε.app _) ≪≫
      (κ₃.app _).symm ≪≫ (hoCat.map (legsComposite f g h)).mapIso (ξ x), ?_⟩
  intro x x' u p p' q q' i j i' j' η θ hη hθ
  let v := Ψ.preimage ((ξ x).hom ≫ u ≫ (ξ x').inv)
  have hv : Ψ.map v = (ξ x).hom ≫ u ≫ (ξ x').inv := Ψ.map_preimage _
  have s₁ := preimageIso_natural κ₁ (ξ x) (ξ x') hv i i'
    (t := (threeFunctor P M N).map η) hη
  have s₂ := preimageIso_natural κ₂ (ξ x) (ξ x') hv j j'
    (t := (threeFunctor P N Q).map θ) hθ
  refine pushIso_natural κ₃ (ξ x) (ξ x') hv _ _
    (t := (threeFunctor P M Q).map (η ▷ q ≫ p' ◁ θ)) ?_
  have h₀ : (threeFunctor P M Q).map (η ▷ q ≫ p' ◁ θ) ≫ (e₀ p' q').inv =
      (e₀ p q).inv ≫
        K.map (Prod.mkHom ((threeFunctor P M N).map η) ((threeFunctor P N Q).map θ)) := by
    rw [Iso.comp_inv_eq, Category.assoc, he₀ η θ, Iso.inv_hom_id_assoc]
  have h₁ : Prod.mkHom ((threeFunctor P M N).map η) ((threeFunctor P N Q).map θ) ≫
      (Iso.prod (i₀ x' p' i') (j₀ x' q' j')).hom =
        (Iso.prod (i₀ x p i) (j₀ x q j)).hom ≫ (Core.witnessPair _ _ _).map v :=
    Prod.ext s₁ s₂
  have h₂ : K.map ((Core.witnessPair _ _ _).map v) ≫ ε.hom.app _ = _ := ε.hom.naturality v
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc]
  rw [reassoc_of% h₀, ← Functor.map_comp_assoc, h₁, Functor.map_comp_assoc, h₂]

end FusionFieldTheory.Handles

/-
Endomorphisms of an arrow that are whiskerings, under maps of spaces.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.CellFunctors
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.ImageBicategory
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.ImageSplit
import Canon.FusionFieldTheory.Proofs.Boundary.TransferImage

/-!
# Whiskering factors

A family of endomorphisms of `W : x ⟶ z` factors through `r : x ⟶ y` and `π : y ⟶ z` if `W` is a
composite of them, along which the endomorphisms of `r` whisker, on classes, to the family. This
passes forwards and backwards along maps that are equivalences on arrows, and along isomorphisms
of either arrow.

* `HigherFusion.HasWhiskerFactor`: the property.
* `HigherFusion.HasWhiskerFactor.map`, `HigherFusion.HasWhiskerFactor.of_map`: along maps.
* `HigherFusion.HasWhiskerFactor.congr`: along isomorphisms.
-/

universe w v₁ u₁ v₂ u₂ v₃

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Extension (homImage homImageComp)
open scoped Bicategory

noncomputable section

namespace HigherFusion

section Named

variable {L : Type u₁} [Bicategory.{v₃, v₁} L] {D : Type u₂} [Bicategory.{w, v₂} D]
  (F : Pseudofunctor L D) {a b c : L} {a₀ b₀ c₀ : D} (ha : F.obj a = a₀) (hb : F.obj b = b₀)
  (hc : F.obj c = c₀) {f : a ⟶ b} {k : b ⟶ c} {u : a ⟶ c} (φ : f ≫ k ≅ u) {f' : a₀ ⟶ b₀}
  {k' : b₀ ⟶ c₀} {u' : a₀ ⟶ c₀} (er : (homImage F ha hb).obj f ≅ f')
  (ek : (homImage F hb hc).obj k ≅ k') (eu : (homImage F ha hc).obj u ≅ u')

/-- The image of an identification of a composite, at named images of the three 1-morphisms. -/
def imageCompIso : f' ≫ k' ≅ u' :=
  Bicategory.whiskerRightIso er.symm k' ≪≫ Bicategory.whiskerLeftIso _ ek.symm ≪≫
    (homImageComp F ha hb hc f k).symm ≪≫ (homImage F ha hc).mapIso φ ≪≫ eu

/-- The image of a conjugate of a whiskering is the conjugate of the whiskering of the image. -/
theorem homImage_map_conj {t : f ⟶ f} {t' : f' ⟶ f'}
    (ht : (homImage F ha hb).map t = er.hom ≫ t' ≫ er.inv) :
    eu.inv ≫ (homImage F ha hc).map (φ.inv ≫ t ▷ k ≫ φ.hom) ≫ eu.hom =
      (imageCompIso F ha hb hc φ er ek eu).inv ≫ t' ▷ k' ≫
        (imageCompIso F ha hb hc φ er ek eu).hom := by
  have h := FusionFieldTheory.Dualizable.HomTransfer.homImage_map_whiskerRight F ha hb hc t k
  rw [← Iso.eq_comp_inv, ht] at h
  simp [imageCompIso, h, ← Bicategory.whisker_exchange_assoc]

/-- An identification in the image is the image of one where the functor of 1-morphisms is an
equivalence. -/
theorem exists_imageCompIso_eq [(homImage F ha hc).Full] [(homImage F ha hc).Faithful]
    (φ' : f' ≫ k' ≅ u') :
    ∃ φ : f ≫ k ≅ u, imageCompIso F ha hb hc φ er ek eu = φ' :=
  ⟨(homImage F ha hc).preimageIso (homImageComp F ha hb hc f k ≪≫
      Bicategory.whiskerLeftIso _ ek ≪≫ Bicategory.whiskerRightIso er _ ≪≫ φ' ≪≫ eu.symm),
    Iso.ext (by simp [imageCompIso])⟩

omit ha hb hc in
/-- Conjugating back and forth. -/
theorem inv_comp_conj_comp_hom {C : Type*} [Category C] {p q : C} (e : p ≅ q) (t : q ⟶ q) :
    e.inv ≫ (e.hom ≫ t ≫ e.inv) ≫ e.hom = t := by simp

end Named

variable {n : ℕ} {X X' : NUpleSimplicialSpace.{0} (n + 3)} (hX : IsCompleteNFoldSegal X)
  (hX' : IsCompleteNFoldSegal X') (g : X ⟶ X') {x y z : X.Obj}

/-- Endomorphisms of `W` indexed by `S` are, on classes and up to an equivalence of the index
category with the endomorphisms of `r`, whiskerings by `π` along an identification of `W` with the
composite of `r` and `π`. -/
def HasWhiskerFactor {W : (X.homSpace x z).Obj} {S : Type u₁} [Category.{v₁} S]
    (G : S ⥤ hoCat ((X.homSpace x z).homSpace W W)) (r : (X.homSpace x y).Obj)
    (π : (X.homSpace y z).Obj) : Prop :=
  ∃ (φ : (arrowHom hX x y).obj (hoCat.mk r) ≫
      (arrowHom hX y z).obj (hoCat.mk π) ≅ (arrowHom hX x z).obj (hoCat.mk W))
    (Λ : S ⥤ hoCat ((X.homSpace x y).homSpace r r)), Λ.IsEquivalence ∧
      ∀ s, (arrowHom hX x z).map (hoCat.homMk (G.obj s).as) =
        φ.inv ≫ (arrowHom hX x y).map (hoCat.homMk (Λ.obj s).as) ▷ _ ≫ φ.hom

/-- The functor of a map between endomorphisms of an arrow and of its image. -/
abbrev endImage (W : (X.homSpace x z).Obj) :
    hoCat ((X.homSpace x z).homSpace W W) ⥤ hoCat ((X'.homSpace (objMap g x) (objMap g z)).homSpace
      (objMap (homSpaceMap g x z) W) (objMap (homSpaceMap g x z) W)) :=
  hoCat.map (homSpaceMap (homSpaceMap g x z) W W)

/-- The reading of an image of a class is the conjugate image of its reading. -/
theorem arrowImage_map_homMk
    (e : arrowHom hX x z ⋙ arrowImage (n := n + 1) hX hX' g x z ≅
      hoCat.map (homSpaceMap g x z) ⋙ arrowHom hX' (objMap g x) (objMap g z))
    {W : (X.homSpace x z).Obj} (t : hoCat ((X.homSpace x z).homSpace W W)) :
    (arrowImage (n := n + 1) hX hX' g x z).map ((arrowHom hX x z).map (hoCat.homMk t.as)) =
      e.hom.app (hoCat.mk W) ≫ (arrowHom hX' (objMap g x) (objMap g z)).map
        (hoCat.homMk ((endImage g W).obj t).as) ≫ e.inv.app (hoCat.mk W) := by
  refine (NatIso.naturality_2 e (hoCat.homMk t.as)).symm.trans ?_
  exact congrArg (fun m => e.hom.app _ ≫ (arrowHom hX' (objMap g x) (objMap g z)).map m ≫
    e.inv.app _) (hoCat.map_map_homMk (homSpaceMap g x z) t.as)

/-- Where the map is fully faithful on arrows, so is its functor of 1-morphisms. -/
theorem full_faithful_arrowImage [(hoCat.map (homSpaceMap g x z)).Full]
    [(hoCat.map (homSpaceMap g x z)).Faithful] :
    (arrowImage (n := n + 1) hX hX' g x z).Full ∧
      (arrowImage (n := n + 1) hX hX' g x z).Faithful := by
  obtain ⟨e⟩ := nonempty_image_arrowHom_iso (hX := hX) hX' g x z
  have : (arrowHom hX x z).IsEquivalence :=
    { faithful := faithful_markedHom (n := n + 1) hX x z
      full := full_markedHom (n := n + 1) hX x z
      essSurj := essSurj_markedHom (n := n + 1) hX x z }
  have := Functor.Full.of_iso e.symm
  have := Functor.Faithful.of_iso e.symm
  let A := arrowImage (n := n + 1) hX hX' g x z
  let F := arrowHom hX x z
  have i : F.inv ⋙ F ⋙ A ≅ A := (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight F.asEquivalence.counitIso A ≪≫ Functor.leftUnitor A
  exact ⟨Functor.Full.of_iso i, Functor.Faithful.of_iso i⟩

variable {hX} {W : (X.homSpace x z).Obj} {S : Type u₁} [Category.{v₁} S]
  {G : S ⥤ hoCat ((X.homSpace x z).homSpace W W)} {r : (X.homSpace x y).Obj}
  {π : (X.homSpace y z).Obj}

/-- **Forwards.** The image of a whiskering factor is one. -/
theorem HasWhiskerFactor.map [(endImage g r).IsEquivalence] (h : HasWhiskerFactor hX G r π) :
    HasWhiskerFactor hX' (G ⋙ endImage g W) (objMap (homSpaceMap g x y) r)
      (objMap (homSpaceMap g y z) π) := by
  obtain ⟨φ, Λ, _, hφ⟩ := h
  obtain ⟨e₁⟩ := nonempty_image_arrowHom_iso (hX := hX) hX' g x y
  obtain ⟨e₂⟩ := nonempty_image_arrowHom_iso (hX := hX) hX' g y z
  obtain ⟨e₃⟩ := nonempty_image_arrowHom_iso (hX := hX) hX' g x z
  refine ⟨imageCompIso _ _ _ _ φ (e₁.app (hoCat.mk r))
    (e₂.app (hoCat.mk π)) (e₃.app (hoCat.mk W)), Λ ⋙ endImage g r, inferInstance, fun s => ?_⟩
  refine Eq.trans ?_ (homImage_map_conj _ _ _ _ φ _ (e₂.app (hoCat.mk π)) _
    (arrowImage_map_homMk hX hX' g e₁ (Λ.obj s)))
  rw [← hφ s]
  refine Eq.trans ?_ (congrArg (fun t => (e₃.app (hoCat.mk W)).inv ≫ t ≫
    (e₃.app (hoCat.mk W)).hom) (arrowImage_map_homMk hX hX' g e₃ (G.obj s))).symm
  exact (inv_comp_conj_comp_hom (e₃.app (hoCat.mk W)) _).symm

/-- **Backwards.** Where the map is an equivalence on the arrows concerned, a family with a
whiskering factor in the image has one. -/
theorem HasWhiskerFactor.of_map [(hoCat.map (homSpaceMap g x z)).Full]
    [(hoCat.map (homSpaceMap g x z)).Faithful] [(endImage g r).IsEquivalence]
    (h : HasWhiskerFactor hX' (G ⋙ endImage g W) (objMap (homSpaceMap g x y) r)
      (objMap (homSpaceMap g y z) π)) :
    HasWhiskerFactor hX G r π := by
  obtain ⟨φ', Λ', _, hφ⟩ := h
  obtain ⟨e₁⟩ := nonempty_image_arrowHom_iso (hX := hX) hX' g x y
  obtain ⟨e₂⟩ := nonempty_image_arrowHom_iso (hX := hX) hX' g y z
  obtain ⟨e₃⟩ := nonempty_image_arrowHom_iso (hX := hX) hX' g x z
  let A := arrowImage (n := n + 1) hX hX' g x z
  obtain ⟨_, _⟩ := full_faithful_arrowImage hX hX' g (x := x) (z := z)
  let er := e₁.app (hoCat.mk r)
  let ek := e₂.app (hoCat.mk π)
  let eu := e₃.app (hoCat.mk W)
  obtain ⟨φ, hi⟩ := exists_imageCompIso_eq (cellsPseudofunctor (n := n + 1) hX.1.1 hX'.1.1 g)
    (obj_markedObj (n := n + 1) hX hX' g x) (obj_markedObj (n := n + 1) hX hX' g y)
    (obj_markedObj (n := n + 1) hX hX' g z) er ek eu φ'
  let Λ := Λ' ⋙ (endImage g r).inv
  refine ⟨φ, Λ, inferInstance, fun s => A.map_injective ?_⟩
  have hΛ : hoCat.homMk (Λ'.obj s).as = hoCat.homMk ((endImage g r).obj (Λ.obj s)).as :=
    homMk_eq_of_iso (isCompleteNFoldSegal_homSpace hX' _ _)
      ((endImage g r).asEquivalence.counitIso.app (Λ'.obj s)).symm
  have h₁ := homImage_map_conj _ _ _ _ φ er ek eu (arrowImage_map_homMk hX hX' g e₁ (Λ.obj s))
  refine (cancel_epi eu.inv).1 ((cancel_mono eu.hom).1 ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans h₁).symm)
  refine (congrArg (fun t => eu.inv ≫ t ≫ eu.hom)
    (arrowImage_map_homMk hX hX' g e₃ (G.obj s))).trans ((inv_comp_conj_comp_hom eu _).trans ?_)
  refine (hφ s).trans ?_
  refine (congrArg (fun t => φ'.inv ≫ (arrowHom hX' _ _).map t ▷ _ ≫ φ'.hom) hΛ).trans ?_
  exact congrArg (fun ψ => Iso.inv ψ ≫ _ ≫ Iso.hom ψ) hi.symm

/-- **Along isomorphisms** of the two arrows, which conjugate the family. -/
theorem HasWhiskerFactor.congr (h : HasWhiskerFactor hX G r π) {r' : (X.homSpace x y).Obj}
    (i : hoCat.mk r ≅ hoCat.mk r') {π' : (X.homSpace y z).Obj} (k : hoCat.mk π ≅ hoCat.mk π')
    {W' : (X.homSpace x z).Obj} (j : hoCat.mk W ≅ hoCat.mk W')
    {G' : S ⥤ hoCat ((X.homSpace x z).homSpace W' W')}
    (hG : ∀ s, hoCat.homMk (G'.obj s).as = j.inv ≫ hoCat.homMk (G.obj s).as ≫ j.hom) :
    HasWhiskerFactor hX G' r' π' := by
  obtain ⟨φ, Λ, _, hφ⟩ := h
  obtain ⟨Ψ, hΨ, hΨ'⟩ := exists_conjFunctor (isCompleteNFoldSegal_homSpace hX x y) i.inv i.hom
  have := hΨ inferInstance inferInstance
  refine ⟨Bicategory.whiskerRightIso ((arrowHom hX x y).mapIso i.symm) _ ≪≫
    Bicategory.whiskerLeftIso _ ((arrowHom hX y z).mapIso k.symm) ≪≫ φ ≪≫
    (arrowHom hX x z).mapIso j, Λ ⋙ Ψ, inferInstance, fun s => ?_⟩
  rw [hG s, Functor.map_comp, Functor.map_comp, hφ s, show hoCat.homMk ((Λ ⋙ Ψ).obj s).as = _
    from hΨ' (Λ.obj s)]
  simp [← Bicategory.whisker_exchange_assoc]

/-- A family which agrees with the composite of a functor and one that factors does so too. -/
theorem HasWhiskerFactor.precomp (h : HasWhiskerFactor hX G r π) {S' : Type u₂} [Category.{v₂} S']
    (J : S' ⥤ S) [J.IsEquivalence] {G' : S' ⥤ hoCat ((X.homSpace x z).homSpace W W)}
    (hG : ∀ s, hoCat.homMk (G'.obj s).as = hoCat.homMk (G.obj (J.obj s)).as) :
    HasWhiskerFactor hX G' r π :=
  have ⟨φ, Λ, _, hφ⟩ := h
  ⟨φ, J ⋙ Λ, inferInstance, fun s =>
    (congrArg (arrowHom hX x z).map (hG s)).trans (hφ (J.obj s))⟩

end HigherFusion

end

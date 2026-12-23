/-
Adjunctions reflected by a pseudofunctor from a Segal space to a dicategory object.
-/
import Canon.CategoryTheory.Bicategory.Biequivalence
import Canon.Lemmas.StatementNotions.Dicategory.AmbidextrousCells
import Canon.Lemmas.StatementNotions.HomotopyBicategory.ComponentFunctor
import Canon.FieldTheoryResults.ConformalNets.FramedTheory.Proofs.CellClasses

/-!
# Adjunctions reflected by a pseudofunctor from a Segal space to a dicategory object

A biequivalence from the homotopy 2-category of a complete 3-fold Segal space to that of a
dicategory object that reflects the classes of 2-cells with one adjoint on both sides also reflects
the adjunctions whose unit and counit are such classes.

## Main results

* `FieldTheoryResults.exists_hasCellAdjunction_right`, `FieldTheoryResults.exists_hasCellAdjunction_left`
-/

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie

noncomputable section

universe w u v

namespace FieldTheoryResults

open StatementNotions StatementNotions.HomotopyOneCategory

/-- A 2-morphism is given by an arrow in its component. -/
theorem homOfComponent_eq {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} {hX : IsNFoldSegal X}
    {a b : HomotopyBicategory X hX} {h : IsSegalSpace (X.homSpace a.obj b.obj).zeroSlice}
    {f g : a ⟶ b} (t : ((X.homSpace a.obj b.obj).homSpace (HomotopyBicategory.Hom.arrow f)
      (HomotopyBicategory.Hom.arrow g)).Obj) {η : f ⟶ g} (e : HEq (component (h := h) t) η) :
    homOfComponent t = η :=
  eq_of_heq e

/-- A component whose class has one adjoint on both sides contains a 1-morphism of this kind, in
any equal space. -/
theorem exists_component_of_ambidextrous {n : ℕ} {W W' : NUpleSimplicialSpace.{u} (n + 2)}
    (e : W = W') {hW : IsNFoldSegal W} {hW' : IsNFoldSegal W'} (hc : IsCompleteNFoldSegal W)
    {h : IsSegalSpace W.zeroSlice} {h' : IsSegalSpace W'.zeroSlice} {p q : W.Obj} {p' q' : W'.Obj}
    (hp : HEq p p') (hq : HEq q q') (c : FirstHoCat.Hom (h := h) ⟨p⟩ ⟨q⟩)
    (hη : ambidextrous (Bicat.of (HomotopyBicategory W hW)) ((componentFunctor hW h).map c)) :
    ∃ (w : (⟨p'⟩ : HomotopyBicategory W' hW') ⟶ ⟨q'⟩)
      (v : (⟨q'⟩ : HomotopyBicategory W' hW') ⟶ ⟨p'⟩), Nonempty (w ⊣ v) ∧ Nonempty (v ⊣ w) ∧
        HEq (component (h := h') (arrowOf w)) c := by
  subst e
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hq
  obtain ⟨w, v, hw, hv, e⟩ := hη
  have := isEquivalence_componentFunctor (hW := hW) (h := h) hc
  exact ⟨w, v, hw, hv, heq_of_eq ((componentFunctor hW h).map_injective
    ((componentFunctor_map_component w).trans e))⟩

/-- The class of a 1-morphism between arrows with one adjoint on both sides. -/
theorem isAmbidextrousCell_of_adjunctions {n : ℕ} {X : NUpleSimplicialSpace.{w} (n + 1 + 2)}
    {hX : IsNFoldSegal X} {a b : HomotopyBicategory X hX} {f g : a ⟶ b}
    {w : (⟨HomotopyBicategory.Hom.arrow f⟩ : HomotopyBicategory (X.homSpace a.obj b.obj)
      (hX.homSpace a.obj b.obj)) ⟶ ⟨HomotopyBicategory.Hom.arrow g⟩}
    {v : (⟨HomotopyBicategory.Hom.arrow g⟩ : HomotopyBicategory (X.homSpace a.obj b.obj)
      (hX.homSpace a.obj b.obj)) ⟶ ⟨HomotopyBicategory.Hom.arrow f⟩} (hw : Nonempty (w ⊣ v))
    (hv : Nonempty (v ⊣ w)) {η : f ⟶ g} (h : cellOf w = η) : IsAmbidextrousCell η :=
  ⟨f, g, Iso.refl f, Iso.refl g, w, v, hw, hv,
    h.symm.trans ((Category.id_comp _).trans (Category.comp_id (cellOf w))).symm⟩

/-- An adjunction with ambidextrous unit and counit gives invertible zigzags through such cells. -/
theorem hasCellAdjunction_of_adjunction {n : ℕ} {X : NUpleSimplicialSpace.{w} (n + 1 + 2)}
    {hX : IsNFoldSegal X} {a b : HomotopyBicategory X hX} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g)
    (hη : IsAmbidextrousCell adj.unit) (hε : IsAmbidextrousCell adj.counit) :
    HasCellAdjunction f g :=
  ⟨adj.unit, adj.counit, by rw [adj.left_triangle]; infer_instance,
    by rw [adj.right_triangle]; infer_instance, hη, hε⟩

open HomotopyTwoCategory in
/-- **Adjunctions are reflected** with their units and counits by a pseudofunctor that is an
equivalence on categories of 1-morphisms and reflects ambidextrous 2-morphisms. -/
theorem hasCellAdjunction_of_map {n : ℕ} {X : NUpleSimplicialSpace.{w} (n + 1 + 2)}
    {hX : IsNFoldSegal X} {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K}
    (F : HomotopyBicategory X hX ⥤ᵖ HomotopyTwoCategory C)
    (hE : ∀ a b, (F.mapFunctor a b).IsEquivalence)
    (hF : ∀ {a b : HomotopyBicategory X hX} {f g : a ⟶ b} {η : f ⟶ g},
      IsAmbidextrous (F.map₂ η) → IsAmbidextrousCell η) {a b : HomotopyBicategory X hX}
    {f : a ⟶ b} {g : b ⟶ a} (h : AreAdjoint (homMk (F.map f)) (homMk (F.map g))) :
    HasCellAdjunction f g := by
  obtain ⟨adj, hu, hv⟩ := h.exists_adjunction
  obtain ⟨adj', hu', hv'⟩ := CobordismGeneral.Values.exists_adjunction_of_map _ adj
  have ku : IsAmbidextrous (F.map₂ adj'.unit) := by
    rw [hu']
    exact .comp (.of_isIso _) (hu.comp (.of_isIso _))
  have kv : IsAmbidextrous (F.map₂ adj'.counit) := by
    rw [hv']
    exact .comp (.of_isIso _) (hv.comp (.of_isIso _))
  exact hasCellAdjunction_of_adjunction adj' (hF ku) (hF kv)

section Arrows

open HomotopyTwoCategory

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K}
  {X X' Y Y' : HomotopyOneCategory (HomotopyTwoCategory C)} {χ : X' ⟶ Y'} {φ : X ⟶ Y} {ψ : Y ⟶ X}

/-- A class isomorphic to a left adjoint has a right adjoint isomorphic to its right adjoint. -/
theorem exists_areAdjoint_right (h : AreAdjoint φ ψ) (i : Arrow.mk χ ≅ Arrow.mk φ) :
    ∃ ω : Y' ⟶ X', Nonempty (Arrow.mk ω ≅ Arrow.mk ψ) ∧ AreAdjoint χ ω := by
  let l : X' ≅ X := Arrow.leftFunc.mapIso i
  let r : Y' ≅ Y := Arrow.rightFunc.mapIso i
  have w : l.hom ≫ φ ≫ r.inv = χ := by
    rw [← Category.assoc, r.comp_inv_eq]
    exact i.hom.w
  exact ⟨(r.hom ≫ ψ) ≫ l.inv, ⟨Arrow.isoMk r l (by simp)⟩,
    w ▸ (AreAdjoint.of_iso l).comp (h.comp (AreAdjoint.of_iso r.symm))⟩

/-- A class isomorphic to a right adjoint has a left adjoint isomorphic to its left adjoint. -/
theorem exists_areAdjoint_left (h : AreAdjoint ψ φ) (i : Arrow.mk χ ≅ Arrow.mk φ) :
    ∃ ω : Y' ⟶ X', Nonempty (Arrow.mk ω ≅ Arrow.mk ψ) ∧ AreAdjoint ω χ := by
  let l : X' ≅ X := Arrow.leftFunc.mapIso i
  let r : Y' ≅ Y := Arrow.rightFunc.mapIso i
  have w : (l.hom ≫ φ) ≫ r.inv = χ := by
    rw [r.comp_inv_eq]
    exact i.hom.w
  exact ⟨r.hom ≫ ψ ≫ l.inv, ⟨Arrow.isoMk r l (by simp)⟩,
    w ▸ (AreAdjoint.of_iso r).comp (h.comp (AreAdjoint.of_iso l.symm))⟩

variable {n : ℕ} {V : NUpleSimplicialSpace.{w} (n + 1 + 2)} {hV : IsNFoldSegal V}
  {a b : HomotopyBicategory V hV}

/-- Every class of 1-morphisms between images is the class of an image. -/
theorem exists_homMk_map_eq {F : HomotopyBicategory V hV ⥤ᵖ HomotopyTwoCategory C}
    (hE : ∀ a b, (F.mapFunctor a b).IsEquivalence)
    (φ : (⟨F.obj a⟩ : HomotopyOneCategory (HomotopyTwoCategory C)) ⟶ ⟨F.obj b⟩) :
    ∃ f : a ⟶ b, homMk (F.map f) = φ := by
  obtain ⟨D, rfl⟩ := Quotient.exists_rep φ
  exact ⟨_, homMk_eq_iff.2 ⟨(F.mapFunctor a b).objObjPreimageIso D⟩⟩

variable {F : Bicat.of (HomotopyBicategory V hV) ⥤ᵖ HomotopyTwoCategory C}
  (hE : ∀ a b, (F.mapFunctor a b).IsEquivalence)
  (hF : ∀ {a b : HomotopyBicategory V hV} {f g : a ⟶ b} {η : f ⟶ g},
    IsAmbidextrous (F.map₂ η) → IsAmbidextrousCell η) {f : a ⟶ b}

include hE hF

/-- An arrow has a right adjoint when its class has one. -/
theorem exists_hasCellAdjunction_right (h : AreAdjoint φ ψ)
    (i : Arrow.mk (homMk (F.map f)) ≅ Arrow.mk φ) :
    ∃ g : b ⟶ a, Nonempty (Arrow.mk (homMk (F.map g)) ≅ Arrow.mk ψ) ∧ HasCellAdjunction f g := by
  obtain ⟨ω, hω, k⟩ := exists_areAdjoint_right h i
  obtain ⟨g, rfl⟩ := exists_homMk_map_eq (hV := hV) hE ω
  exact ⟨g, hω, hasCellAdjunction_of_map (hX := hV) F hE hF k⟩

/-- An arrow has a left adjoint when its class has one. -/
theorem exists_hasCellAdjunction_left (h : AreAdjoint ψ φ)
    (i : Arrow.mk (homMk (F.map f)) ≅ Arrow.mk φ) :
    ∃ g : b ⟶ a, Nonempty (Arrow.mk (homMk (F.map g)) ≅ Arrow.mk ψ) ∧ HasCellAdjunction g f := by
  obtain ⟨ω, hω, k⟩ := exists_areAdjoint_left h i
  obtain ⟨g, rfl⟩ := exists_homMk_map_eq (hV := hV) hE ω
  exact ⟨g, hω, hasCellAdjunction_of_map (hX := hV) F hE hF k⟩

end Arrows

end FieldTheoryResults

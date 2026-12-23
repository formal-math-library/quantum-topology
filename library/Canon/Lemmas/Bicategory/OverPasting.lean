/-
Pastings of squares over pastings of squares along a homomorphism.
-/
import Canon.Lemmas.Bicategory.OverNatural
import Canon.CategoryTheory.Bicategory.TwoCore

/-!
# Pastings over pastings

If the sides of squares of `A` lie over those of squares of `D` along `F : A ⥤ᵖ D`, and so do the
squares, then the pastings, conjugates and mates of the former lie over those of the latter.
Commutations of squares of `D` therefore reflect to `A`
(`Pseudofunctor.OverCell.legsComm`, `Pseudofunctor.OverCell.squareComm`).
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Pseudofunctor.OverCell

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {F : A ⥤ᵖ D} {p q r p' q' r' : D} {P Q R P' Q' R' : A}
  {e : p ⟶ F.obj P} {f : q ⟶ F.obj Q} {g : r ⟶ F.obj R}
  {e' : p' ⟶ F.obj P'} {f' : q' ⟶ F.obj Q'} {g' : r' ⟶ F.obj R'}
  {x : p ⟶ q} {X : P ⟶ Q} {nx : x ≫ f ≅ e ≫ F.map X}
  {y : q ⟶ r} {Y : Q ⟶ R} {ny : y ≫ g ≅ f ≫ F.map Y}
  {x' : p' ⟶ q'} {X' : P' ⟶ Q'} {nx' : x' ≫ f' ≅ e' ≫ F.map X'}
  {y' : q' ⟶ r'} {Y' : Q' ⟶ R'} {ny' : y' ≫ g' ≅ f' ≫ F.map Y'}
  {u : p ⟶ p'} {U : P ⟶ P'} {nu : u ≫ e' ≅ e ≫ F.map U}
  {v : q ⟶ q'} {V : Q ⟶ Q'} {nv : v ≫ f' ≅ f ≫ F.map V}
  {w : r ⟶ r'} {W : R ⟶ R'} {nw : w ≫ g' ≅ g ≫ F.map W}

/-- An identity square lies over an identity square. -/
theorem idNat (n : u ≫ e' ≅ e ≫ F.map U) :
    F.OverCell (F.compOver n (F.idOver e')) (F.compOver (F.idOver e) n) (Bicategory.idNat u).hom
      (Bicategory.idNat U).hom :=
  (rightUnitor_hom n).comp (leftUnitor_inv n)

/-- A unit square lies over a unit square. -/
theorem unitSquare (n : u ≫ e' ≅ e ≫ F.map U) :
    F.OverCell (F.compOver (F.idOver e) n) (F.compOver n (F.idOver e'))
      (Bicategory.unitSquare u).hom (Bicategory.unitSquare U).hom :=
  (leftUnitor_hom n).comp (rightUnitor_inv n)

/-- A pasting of squares side by side lies over one. -/
theorem pasteNat {n : u ≫ x' ≅ x ≫ v} {N : U ≫ X' ≅ X ≫ V} {m : v ≫ y' ≅ y ≫ w}
    {M : V ≫ Y' ≅ Y ≫ W}
    (h : F.OverCell (F.compOver nu nx') (F.compOver nx nv) n.hom N.hom)
    (h' : F.OverCell (F.compOver nv ny') (F.compOver ny nw) m.hom M.hom) :
    F.OverCell (F.compOver nu (F.compOver nx' ny')) (F.compOver (F.compOver nx ny) nw)
      (Bicategory.pasteNat n m).hom (Bicategory.pasteNat N M).hom :=
  (associator_inv nu nx' ny').comp <| (h.whiskerRight ny').comp <|
    (associator_hom nx nv ny').comp <| (h'.whiskerLeft nx).comp (associator_inv nx ny nw)

/-- A pasting of squares one above the other lies over one. -/
theorem sqVPaste {s a : D} {S A₀ : A} {k : s ⟶ F.obj S} {i : a ⟶ F.obj A₀}
    {z : s ⟶ a} {Z : S ⟶ A₀} {nz : z ≫ i ≅ k ≫ F.map Z}
    {c : p' ⟶ s} {C : P' ⟶ S} {nc : c ≫ k ≅ e' ≫ F.map C}
    {d : q' ⟶ a} {E : Q' ⟶ A₀} {nd : d ≫ i ≅ f' ≫ F.map E}
    {n : u ≫ x' ≅ x ≫ v} {N : U ≫ X' ≅ X ≫ V} {m : c ≫ z ≅ x' ≫ d} {M : C ≫ Z ≅ X' ≫ E}
    (h : F.OverCell (F.compOver nu nx') (F.compOver nx nv) n.hom N.hom)
    (h' : F.OverCell (F.compOver nc nz) (F.compOver nx' nd) m.hom M.hom) :
    F.OverCell (F.compOver (F.compOver nu nc) nz) (F.compOver nx (F.compOver nv nd))
      (Bicategory.sqVPaste n m).hom (Bicategory.sqVPaste N M).hom :=
  (associator_hom nu nc nz).comp <| (h'.whiskerLeft nu).comp <|
    (associator_inv nu nx' nd).comp <| (h.whiskerRight nd).comp (associator_hom nx nv nd)

/-- A conjugate square lies over a conjugate square. -/
theorem conjSquare {x₂ : p ⟶ q} {X₂ : P ⟶ Q} {nx₂ : x₂ ≫ f ≅ e ≫ F.map X₂}
    {x₂' : p' ⟶ q'} {X₂' : P' ⟶ Q'} {nx₂' : x₂' ≫ f' ≅ e' ≫ F.map X₂'}
    {n : u ≫ x' ≅ x ≫ v} {N : U ≫ X' ≅ X ≫ V} {i : x ≅ x₂} {I : X ≅ X₂} {i' : x' ≅ x₂'}
    {I' : X' ≅ X₂'} (h : F.OverCell (F.compOver nu nx') (F.compOver nx nv) n.hom N.hom)
    (hi : F.OverCell nx nx₂ i.hom I.hom) (hi' : F.OverCell nx' nx₂' i'.hom I'.hom) :
    F.OverCell (F.compOver nu nx₂') (F.compOver nx₂ nv) (Bicategory.conjSquare n i i').hom
      (Bicategory.conjSquare N I I').hom :=
  (hi'.inv.whiskerLeft nu).comp <| h.comp (hi.whiskerRight nv)

/-- A mate of a square lies over a mate of a square. -/
theorem mateSquare {u' : p' ⟶ p} {U' : P' ⟶ P} {nu' : u' ≫ e ≅ e' ≫ F.map U'}
    {v' : q' ⟶ q} {V' : Q' ⟶ Q} {nv' : v' ≫ f ≅ f' ≫ F.map V'}
    {η : 𝟙 q ≅ v ≫ v'} {H : 𝟙 Q ≅ V ≫ V'} {ε : u' ≫ u ≅ 𝟙 p'} {E : U' ≫ U ≅ 𝟙 P'}
    {n : u ≫ x' ≅ x ≫ v} {N : U ≫ X' ≅ X ≫ V}
    (hη : F.OverCell (F.idOver f) (F.compOver nv nv') η.hom H.hom)
    (hε : F.OverCell (F.compOver nu' nu) (F.idOver e') ε.hom E.hom)
    (h : F.OverCell (F.compOver nu nx') (F.compOver nx nv) n.hom N.hom) :
    F.OverCell (F.compOver nu' nx) (F.compOver nx' nv') (Bicategory.mateSquare η ε n).hom
      (Bicategory.mateSquare H E N).hom :=
  (((rightUnitor_inv nx).comp <| (hη.whiskerLeft nx).comp <| (associator_inv nx nv nv').comp <|
      (h.inv.whiskerRight nv').comp (associator_hom nu nx' nv')).whiskerLeft nu').comp <|
    (associator_inv nu' nu (F.compOver nx' nv')).comp <|
      (hε.whiskerRight _).comp (leftUnitor_hom _)

/-- A 2-cell lies over another if it does so after whiskering on the right with a square over an
equivalence. -/
theorem of_whiskerRight {u' : p ⟶ p'} {U' : P ⟶ P'} {nu' : u' ≫ e' ≅ e ≫ F.map U'}
    (hX : Bicategory.IsEquivalence X') {t : u ⟶ u'} {S : U ⟶ U'}
    (h : F.OverCell (F.compOver nu nx') (F.compOver nu' nx') (t ▷ x') (S ▷ X')) :
    F.OverCell nu nu' t S := by
  obtain ⟨i, ⟨η⟩, -⟩ := SymBicatGeneral.isEquivalence_pseudofunctor_map F hX
  refine eq_of_whiskerRight η.symm ?_
  rw [← cancel_epi ((α_ u x' f').hom ≫ u ◁ nx'.hom ≫ (α_ u e' (F.map X')).inv),
    ← cancel_mono ((α_ e (F.map U') (F.map X')).hom ≫ e ◁ (F.mapComp U' X').inv)]
  simp only [OverCell, LegsComm, compOver, Bicategory.sqVPaste, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Pseudofunctor.map₂_whisker_right, whiskerLeft_comp,
    Category.assoc] at h
  simp only [comp_whiskerRight, Category.assoc]
  refine Eq.trans ?_ (h.trans ?_)
  · calc
      _ = 𝟙 _ ⊗≫ (u ◁ nx'.hom ≫ t ▷ (e' ≫ F.map X')) ⊗≫ nu'.hom ▷ F.map X' ⊗≫
            e ◁ (F.mapComp U' X').inv := by bicategory
      _ = 𝟙 _ ⊗≫ (t ▷ (x' ≫ f') ≫ u' ◁ nx'.hom) ⊗≫ nu'.hom ▷ F.map X' ⊗≫
            e ◁ (F.mapComp U' X').inv := by rw [whisker_exchange]
      _ = _ := by bicategory
  · simp

/-- A 2-cell lies over another if it does so after whiskering on the left with an equivalence. -/
theorem of_whiskerLeft {v' : q ⟶ q'} {V' : Q ⟶ Q'} {nv' : v' ≫ f' ≅ f ≫ F.map V'}
    (hx : Bicategory.IsEquivalence x) {t : v ⟶ v'} {S : V ⟶ V'}
    (h : F.OverCell (F.compOver nx nv) (F.compOver nx nv') (x ◁ t) (X ◁ S)) :
    F.OverCell nv nv' t S := by
  refine SymBicatGeneral.whiskerLeft_injective_of_isEquivalence hx _ _ ?_
  rw [← cancel_epi (α_ x v f').hom, ← cancel_mono ((α_ x f (F.map V')).inv ≫
    nx.hom ▷ F.map V' ≫ (α_ e (F.map X) (F.map V')).hom ≫ e ◁ (F.mapComp X V').inv)]
  simp only [OverCell, LegsComm, compOver, Bicategory.sqVPaste, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Pseudofunctor.map₂_whisker_left, whiskerLeft_comp,
    Category.assoc] at h
  simp only [whiskerLeft_comp, Category.assoc]
  refine Eq.trans ?_ (h.trans ?_)
  · simp
  · calc
      _ = 𝟙 _ ⊗≫ x ◁ nv.hom ⊗≫ nx.hom ▷ F.map V ⊗≫
            e ◁ (((F.mapComp X V).inv ≫ (F.mapComp X V).hom) ≫ F.map X ◁ F.map₂ S) ⊗≫
            e ◁ (F.mapComp X V').inv := by bicategory
      _ = 𝟙 _ ⊗≫ x ◁ nv.hom ⊗≫ (nx.hom ▷ F.map V ≫ (e ≫ F.map X) ◁ F.map₂ S) ⊗≫
            e ◁ (F.mapComp X V').inv := by rw [Iso.inv_hom_id]; bicategory
      _ = _ := by rw [← whisker_exchange]; bicategory

/-- A 1-cell under an equivalence, between ends that are equivalences, is an equivalence. -/
theorem isEquivalence_of_under (nu : u ≫ e' ≅ e ≫ F.map U) (he : Bicategory.IsEquivalence e)
    (he' : Bicategory.IsEquivalence e') (hU : Bicategory.IsEquivalence U) :
    Bicategory.IsEquivalence u := by
  obtain ⟨c, ⟨η'⟩, ⟨ε'⟩⟩ := he'
  have h : Bicategory.IsEquivalence ((e ≫ F.map U) ≫ c) :=
    (he.comp (SymBicatGeneral.isEquivalence_pseudofunctor_map F hU)).comp
      ⟨e', ⟨ε'.symm⟩, ⟨η'.symm⟩⟩
  let i : (e ≫ F.map U) ≫ c ≅ u :=
    whiskerRightIso nu.symm c ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso u η'.symm ≪≫ ρ_ u
  obtain ⟨d, ⟨η⟩, ⟨ε⟩⟩ := h
  exact ⟨d, ⟨η ≪≫ whiskerRightIso i d⟩, ⟨(whiskerLeftIso d i).symm ≪≫ ε⟩⟩

variable [∀ a b : A, (F.mapFunctor a b).IsEquivalence]

/-- Commutations of pairs of 2-cells between legs with two squares reflect. -/
theorem legsComm (he : Bicategory.IsEquivalence e)
    {u₂ : p ⟶ p'} {U₂ : P ⟶ P'} {nu₂ : u₂ ≫ e' ≅ e ≫ F.map U₂}
    {v₂ : q ⟶ q'} {V₂ : Q ⟶ Q'} {nv₂ : v₂ ≫ f' ≅ f ≫ F.map V₂}
    {n : u ≫ x' ≅ x ≫ v} {N : U ≫ X' ≅ X ≫ V} {m : u₂ ≫ x' ≅ x ≫ v₂}
    {M : U₂ ≫ X' ≅ X ≫ V₂} {s : u ⟶ u₂} {S : U ⟶ U₂} {t : v ⟶ v₂} {T : V ⟶ V₂}
    (h : F.OverCell (F.compOver nu nx') (F.compOver nx nv) n.hom N.hom)
    (h₂ : F.OverCell (F.compOver nu₂ nx') (F.compOver nx nv₂) m.hom M.hom)
    (hs : F.OverCell nu nu₂ s S) (ht : F.OverCell nv nv₂ t T) (hl : LegsComm n m s t) :
    LegsComm N M S T :=
  OverCell.unique he ((hs.whiskerRight nx').comp h₂) (h.comp (ht.whiskerLeft nx)) hl

/-- Commutations of pairs of 2-cells between ends with two squares reflect. -/
theorem squareComm (he : Bicategory.IsEquivalence e)
    {x₂ : p ⟶ q} {X₂ : P ⟶ Q} {nx₂ : x₂ ≫ f ≅ e ≫ F.map X₂}
    {x₂' : p' ⟶ q'} {X₂' : P' ⟶ Q'} {nx₂' : x₂' ≫ f' ≅ e' ≫ F.map X₂'}
    {n : u ≫ x' ≅ x ≫ v} {N : U ≫ X' ≅ X ≫ V} {m : u ≫ x₂' ≅ x₂ ≫ v}
    {M : U ≫ X₂' ≅ X₂ ≫ V} {s : x ⟶ x₂} {S : X ⟶ X₂} {t : x' ⟶ x₂'} {T : X' ⟶ X₂'}
    (h : F.OverCell (F.compOver nu nx') (F.compOver nx nv) n.hom N.hom)
    (h₂ : F.OverCell (F.compOver nu nx₂') (F.compOver nx₂ nv) m.hom M.hom)
    (hs : F.OverCell nx nx₂ s S) (ht : F.OverCell nx' nx₂' t T) (hl : SquareComm n m s t) :
    SquareComm N M S T :=
  OverCell.unique he ((ht.whiskerLeft nu).comp h₂) (h.comp (hs.whiskerRight nv)) hl

end CategoryTheory.Pseudofunctor.OverCell

namespace CategoryTheory.Bicategory.MonoidalHomomorphismData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}
  {H : MonoidalHomomorphismData U U'} {p q p' q' r s r' s' : M'} {P Q P' Q' R T R' T' : M}
  {e : p ⟶ H.obj P} {f : q ⟶ H.obj Q} {e' : p' ⟶ H.obj P'} {f' : q' ⟶ H.obj Q'}
  {i : r ⟶ H.obj R} {j : s ⟶ H.obj T} {i' : r' ⟶ H.obj R'} {j' : s' ⟶ H.obj T'}
  {x : p ⟶ q} {X : P ⟶ Q} {nx : x ≫ f ≅ e ≫ H.map X}
  {x' : p' ⟶ q'} {X' : P' ⟶ Q'} {nx' : x' ≫ f' ≅ e' ≫ H.map X'}
  {u : p ⟶ p'} {V₀ : P ⟶ P'} {nu : u ≫ e' ≅ e ≫ H.map V₀}
  {v : q ⟶ q'} {V₁ : Q ⟶ Q'} {nv : v ≫ f' ≅ f ≫ H.map V₁}
  {y : r ⟶ s} {Y : R ⟶ T} {ny : y ≫ j ≅ i ≫ H.map Y}
  {y' : r' ⟶ s'} {Y' : R' ⟶ T'} {ny' : y' ≫ j' ≅ i' ≫ H.map Y'}
  {c : r ⟶ r'} {W₀ : R ⟶ R'} {nc : c ≫ i' ≅ i ≫ H.map W₀}
  {d : s ⟶ s'} {W₁ : T ⟶ T'} {nd : d ≫ j' ≅ j ≫ H.map W₁}

/-- A tensor of squares lies over a tensor of squares. -/
theorem overCell_tensorNat {n : u ≫ x' ≅ x ≫ v} {N : V₀ ≫ X' ≅ X ≫ V₁}
    {m : c ≫ y' ≅ y ≫ d} {N' : W₀ ≫ Y' ≅ Y ≫ W₁}
    (h : H.toPseudofunctor.OverCell (H.toPseudofunctor.compOver nu nx')
      (H.toPseudofunctor.compOver nx nv) n.hom N.hom)
    (h' : H.toPseudofunctor.OverCell (H.toPseudofunctor.compOver nc ny')
      (H.toPseudofunctor.compOver ny nd) m.hom N'.hom) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.tensorSquare nu nc) (H.tensorSquare nx' ny'))
      (H.toPseudofunctor.compOver (H.tensorSquare nx ny) (H.tensorSquare nv nd))
      (S'.tensorNat n m).hom (S.tensorNat N N').hom :=
  (overCell_tensorator nu nx' nc ny').comp <|
    (overCell_tensorHomIso h h').comp (overCell_tensorator_inv nx nv ny nd)

end CategoryTheory.Bicategory.MonoidalHomomorphismData

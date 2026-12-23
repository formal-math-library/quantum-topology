/-
Cusps, saddles and circles on elbows with twists.
-/
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.Unoriented.Orientation.Swallowtail
import Canon.Other.Proofs.Lemmas.Category.Bicategory.TwistedAdjunction
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.UniversalModel

/-!
# Cusps and saddles on elbows with twists

Two elbows on one object, each isomorphic to its composite with the braiding by cells that square
to the syllepsis, carry from one cusp the cusps of the oriented elbow cells on them and the cusp
of the reflected zigzag. If the cap does not see which elbow is twisted, neither does the
cosaddle; if the saddle does not, neither does the cup.

## Main results

* `Canon.Bord2.Twisted.reflectedCusp_eq`, `Canon.Bord2.Twisted.turnedFlip_minusCusp`: the two
  oriented cusps on turned elbows.
* `Canon.Bord2.Twisted.cosaddle_invariant`, `Canon.Bord2.Twisted.symmetryCup_of_invariant`.
* `Canon.Bord2.ElbowCells.swallowtailRev_comp_swallowtail`: the two swallowtails are inverse.
-/

namespace Canon.Bord2

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalBicategory

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- Changing both elbows of the second zigzag twice. -/
theorem zigzagSndCongr_trans {a b : M} {e e₁ e₂ : tensorObj a b ⟶ unit}
    {c c₁ c₂ : unit ⟶ tensorObj b a} (i : e ≅ e₁) (i' : e₁ ≅ e₂) (j : c ≅ c₁) (j' : c₁ ≅ c₂) :
    zigzagSndCongr (i ≪≫ i') (j ≪≫ j') = zigzagSndCongr i j ≪≫ zigzagSndCongr i' j' := by
  have h₁ : tensorHom₂ (j.hom ≫ j'.hom) (𝟙 (𝟙 b)) =
      tensorHom₂ j.hom (𝟙 (𝟙 b)) ≫ tensorHom₂ j'.hom (𝟙 (𝟙 b)) := by
    rw [← HomFunctor.tensorHom₂_comp, Category.comp_id]
  have h₂ : tensorHom₂ (𝟙 (𝟙 b)) (i.hom ≫ i'.hom) =
      tensorHom₂ (𝟙 (𝟙 b)) i.hom ≫ tensorHom₂ (𝟙 (𝟙 b)) i'.hom := by
    rw [← HomFunctor.tensorHom₂_comp, Category.comp_id]
  let l := (SymmetricMonoidalBicategoryData.leftUnitor b).inv
  let α := (SymmetricMonoidalBicategoryData.associator b a b).hom
  let r := (SymmetricMonoidalBicategoryData.rightUnitor b).inv
  apply Iso.ext
  change l ◁ (tensorHom₂ (j.hom ≫ j'.hom) (𝟙 (𝟙 b)) ▷ (α ≫ tensorHom (𝟙 b) e ≫ r) ≫
      tensorHom c₂ (𝟙 b) ◁ α ◁ tensorHom₂ (𝟙 (𝟙 b)) (i.hom ≫ i'.hom) ▷ r) =
    l ◁ (tensorHom₂ j.hom (𝟙 (𝟙 b)) ▷ (α ≫ tensorHom (𝟙 b) e ≫ r) ≫
      tensorHom c₁ (𝟙 b) ◁ α ◁ tensorHom₂ (𝟙 (𝟙 b)) i.hom ▷ r) ≫
    l ◁ (tensorHom₂ j'.hom (𝟙 (𝟙 b)) ▷ (α ≫ tensorHom (𝟙 b) e₁ ≫ r) ≫
      tensorHom c₂ (𝟙 b) ◁ α ◁ tensorHom₂ (𝟙 (𝟙 b)) i'.hom ▷ r)
  rw [h₁, h₂, ← Bicategory.whiskerLeft_comp]
  refine congrArg (l ◁ ·) ?_
  simp only [comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  rw [← whisker_exchange_assoc]

/-- Changing both elbows of the first zigzag twice. -/
theorem zigzagFstCongr_trans {a b : M} {e e₁ e₂ : tensorObj a b ⟶ unit}
    {c c₁ c₂ : unit ⟶ tensorObj b a} (i : e ≅ e₁) (i' : e₁ ≅ e₂) (j : c ≅ c₁) (j' : c₁ ≅ c₂) :
    zigzagFstCongr (i ≪≫ i') (j ≪≫ j') = zigzagFstCongr i j ≪≫ zigzagFstCongr i' j' := by
  have h₁ : tensorHom₂ (𝟙 (𝟙 a)) (j.hom ≫ j'.hom) =
      tensorHom₂ (𝟙 (𝟙 a)) j.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) j'.hom := by
    rw [← HomFunctor.tensorHom₂_comp, Category.comp_id]
  have h₂ : tensorHom₂ (i.hom ≫ i'.hom) (𝟙 (𝟙 a)) =
      tensorHom₂ i.hom (𝟙 (𝟙 a)) ≫ tensorHom₂ i'.hom (𝟙 (𝟙 a)) := by
    rw [← HomFunctor.tensorHom₂_comp, Category.comp_id]
  let r := (SymmetricMonoidalBicategoryData.rightUnitor a).hom
  let α := (SymmetricMonoidalBicategoryData.associator a b a).inv
  let l := (SymmetricMonoidalBicategoryData.leftUnitor a).hom
  apply Iso.ext
  change r ◁ (tensorHom₂ (𝟙 (𝟙 a)) (j.hom ≫ j'.hom) ▷ (α ≫ tensorHom e (𝟙 a) ≫ l) ≫
      tensorHom (𝟙 a) c₂ ◁ α ◁ tensorHom₂ (i.hom ≫ i'.hom) (𝟙 (𝟙 a)) ▷ l) =
    r ◁ (tensorHom₂ (𝟙 (𝟙 a)) j.hom ▷ (α ≫ tensorHom e (𝟙 a) ≫ l) ≫
      tensorHom (𝟙 a) c₁ ◁ α ◁ tensorHom₂ i.hom (𝟙 (𝟙 a)) ▷ l) ≫
    r ◁ (tensorHom₂ (𝟙 (𝟙 a)) j'.hom ▷ (α ≫ tensorHom e₁ (𝟙 a) ≫ l) ≫
      tensorHom (𝟙 a) c₂ ◁ α ◁ tensorHom₂ i'.hom (𝟙 (𝟙 a)) ▷ l)
  rw [h₁, h₂, ← Bicategory.whiskerLeft_comp]
  refine congrArg (r ◁ ·) ?_
  simp only [comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  rw [← whisker_exchange_assoc]

/-- Not changing the elbows of the first zigzag changes nothing. -/
theorem zigzagFstCongr_refl {a b : M} (e : tensorObj a b ⟶ unit) (c : unit ⟶ tensorObj b a) :
    zigzagFstCongr (Iso.refl e) (Iso.refl c) = Iso.refl _ := by
  simp only [zigzagFstCongr, Unoriented.tensorIso_refl]
  ext
  simp

/-- Not changing the elbows of the second zigzag changes nothing. -/
theorem zigzagSndCongr_refl {a b : M} (e : tensorObj a b ⟶ unit) (c : unit ⟶ tensorObj b a) :
    zigzagSndCongr (Iso.refl e) (Iso.refl c) = Iso.refl _ := by
  simp only [zigzagSndCongr, Unoriented.tensorIso_refl]
  ext
  simp

/-- Changing the elbows of the first zigzag back. -/
theorem zigzagFstCongr_symm {a b : M} {e e₁ : tensorObj a b ⟶ unit}
    {c c₁ : unit ⟶ tensorObj b a} (i : e ≅ e₁) (j : c ≅ c₁) :
    zigzagFstCongr i.symm j.symm = (zigzagFstCongr i j).symm := by
  have h : zigzagFstCongr i j ≪≫ zigzagFstCongr i.symm j.symm = Iso.refl _ := by
    rw [← zigzagFstCongr_trans, Iso.self_symm_id, Iso.self_symm_id, zigzagFstCongr_refl]
  rw [← Iso.trans_refl (zigzagFstCongr i j).symm, ← h, Iso.symm_self_id_assoc]

/-- Changing the elbows of the second zigzag back. -/
theorem zigzagSndCongr_symm {a b : M} {e e₁ : tensorObj a b ⟶ unit}
    {c c₁ : unit ⟶ tensorObj b a} (i : e ≅ e₁) (j : c ≅ c₁) :
    zigzagSndCongr i.symm j.symm = (zigzagSndCongr i j).symm := by
  have h : zigzagSndCongr i j ≪≫ zigzagSndCongr i.symm j.symm = Iso.refl _ := by
    rw [← zigzagSndCongr_trans, Iso.self_symm_id, Iso.self_symm_id, zigzagSndCongr_refl]
  rw [← Iso.trans_refl (zigzagSndCongr i j).symm, ← h, Iso.symm_self_id_assoc]

namespace ElbowCells

variable {a b : M} {e : tensorObj a b ⟶ unit} {c : unit ⟶ tensorObj a b}
  {e' : tensorObj b a ⟶ unit} {c' : unit ⟶ tensorObj b a} (d : ElbowCells a b e c e' c')

/-- The two swallowtails on the coevaluation are inverse, when the cusps are. -/
theorem swallowtailRev_comp_swallowtail (hp : d.cuspFst.hom ≫ d.cuspFst.inv = 𝟙 _)
    (hq : d.cuspSnd.inv ≫ d.cuspSnd.hom = 𝟙 _) : d.swallowtailRev ≫ d.swallowtail = 𝟙 c' := by
  dsimp only [swallowtailRev, swallowtail]
  simp only [Bicategory.whiskerLeft_comp, Category.assoc, Iso.hom_inv_id_assoc,
    whiskerLeft_hom_inv_assoc]
  rw [← Bicategory.whiskerLeft_comp_assoc c' (tensorHom₂ (𝟙 (𝟙 b)) d.cuspFst.hom),
    ← HomFunctor.tensorHom₂_comp, hp, Category.comp_id, HomFunctor.tensorHom₂_id,
    Bicategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id_assoc,
    ← Bicategory.whiskerLeft_comp_assoc c' (tensorHom₂ d.cuspSnd.inv (𝟙 (𝟙 a))),
    ← HomFunctor.tensorHom₂_comp, hq, Category.comp_id, HomFunctor.tensorHom₂_id,
    Bicategory.whiskerLeft_id, Category.id_comp, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id]

/-- The two swallowtails on the evaluation are inverse, when the cusps are. -/
theorem swallowtailEvRev_comp_swallowtailEv (hp : d.cuspFst.hom ≫ d.cuspFst.inv = 𝟙 _)
    (hq : d.cuspSnd.inv ≫ d.cuspSnd.hom = 𝟙 _) :
    d.swallowtailEvRev ≫ d.swallowtailEv = 𝟙 e := by
  dsimp only [swallowtailEvRev, swallowtailEv]
  simp only [comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc,
    hom_inv_whiskerRight_assoc]
  rw [← comp_whiskerRight_assoc (tensorHom₂ d.cuspFst.hom (𝟙 (𝟙 b))),
    ← HomFunctor.tensorHom₂_comp, hp, Category.comp_id, HomFunctor.tensorHom₂_id,
    id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc,
    ← comp_whiskerRight_assoc (tensorHom₂ (𝟙 (𝟙 a)) d.cuspSnd.inv),
    ← HomFunctor.tensorHom₂_comp, hq, Category.comp_id, HomFunctor.tensorHom₂_id,
    id_whiskerRight, Category.id_comp, inv_hom_whiskerRight_assoc, Iso.inv_hom_id]

end ElbowCells

namespace Twisted

variable {x : M} {e : tensorObj x x ⟶ unit} {c : unit ⟶ tensorObj x x}
  (T : e ≅ braiding x x ≫ e) (C : c ≅ c ≫ braiding x x) (p : zigzagFst e c ≅ 𝟙 x)

/-- The oriented cusp of the positive point. -/
abbrev plusCusp : zigzagFst e (c ≫ braiding x x) ≅ 𝟙 x :=
  (zigzagFstCongr (Iso.refl e) C).symm ≪≫ p

/-- The oriented cusp of the negative point. -/
abbrev minusCusp : zigzagSnd e (c ≫ braiding x x) ≅ 𝟙 x :=
  zigzagSndCongr T (Iso.refl _) ≪≫ zigzagFlip e c ≪≫ p

/-- The cusp of the reflected zigzag. -/
abbrev reflectedCusp : zigzagSnd e c ≅ 𝟙 x :=
  zigzagSndCongr (Iso.refl e) C ≪≫ minusCusp T p

/-- The reflected cusp is the positive one moved to the turned elbows and back. -/
theorem reflectedCusp_eq
    (hC : C ≪≫ whiskerRightIso C (braiding x x) = coevBraidTwice c) :
    reflectedCusp T C p = zigzagSndCongr T (Iso.refl c) ≪≫
      (zigzagSndCongr (Iso.refl (braiding x x ≫ e)) (coevBraidTwice c) ≪≫
        zigzagFlip e (c ≫ braiding x x)) ≪≫ plusCusp C p := by
  have hn : zigzagFlip e c ≪≫ zigzagFstCongr (Iso.refl e) C =
      zigzagSndCongr (Iso.refl (braiding x x ≫ e)) (whiskerRightIso C (braiding x x)) ≪≫
        zigzagFlip e (c ≫ braiding x x) := by
    ext
    have h := zigzagFlip_natural (Iso.refl e) C
    rwa [show whiskerLeftIso (braiding x x) (Iso.refl e) = Iso.refl _ from
      Iso.ext (Bicategory.whiskerLeft_id _ _)] at h
  calc _ = zigzagSndCongr T C ≪≫ zigzagFlip e c ≪≫ p := by
        rw [reflectedCusp, minusCusp, ← Iso.trans_assoc, ← zigzagSndCongr_trans, Iso.refl_trans,
          Iso.trans_refl]
    _ = zigzagSndCongr T C ≪≫ (zigzagFlip e c ≪≫ zigzagFstCongr (Iso.refl e) C) ≪≫
          plusCusp C p := by
        rw [plusCusp, Iso.trans_assoc, Iso.self_symm_id_assoc]
    _ = (zigzagSndCongr T C ≪≫
          zigzagSndCongr (Iso.refl (braiding x x ≫ e)) (whiskerRightIso C (braiding x x))) ≪≫
          zigzagFlip e (c ≫ braiding x x) ≪≫ plusCusp C p := by
        rw [hn]; simp only [Iso.trans_assoc]
    _ = _ := by
        rw [← zigzagSndCongr_trans, hC, Iso.trans_refl, Iso.trans_assoc, ← Iso.trans_assoc
          (zigzagSndCongr T (Iso.refl c)), ← zigzagSndCongr_trans, Iso.trans_refl,
          Iso.refl_trans]

/-- The negative cusp moved to the turned elbows is the cusp of the point, twisted. -/
theorem turnedFlip_minusCusp (hT : T ≪≫ whiskerLeftIso (braiding x x) T = evBraidTwice e) :
    ((zigzagFlip (braiding x x ≫ e) c).symm ≪≫
        zigzagSndCongr (evBraidTwice e).symm (Iso.refl _)) ≪≫ minusCusp T p =
      (zigzagFstCongr T (Iso.refl c)).symm ≪≫ p := by
  rw [minusCusp, ← Iso.trans_assoc (zigzagSndCongr T (Iso.refl _)),
    ← Unoriented.zigzagFlip_turn T hT, ← Iso.trans_assoc, ← Iso.trans_assoc, Iso.self_symm_id,
    Iso.refl_trans]

section Saddles

variable {T C} (hT : T ≪≫ whiskerLeftIso (braiding x x) T = evBraidTwice e)

include hT

/-- If the cap does not see which elbow is twisted, turning fixes the cosaddle. -/
theorem cosaddle_invariant (s : e ≫ c ⟶ 𝟙 _) (si : 𝟙 _ ⟶ e ≫ c) (cap : c ≫ e ⟶ 𝟙 unit)
    (h₁ : (λ_ e).inv ≫ si ▷ e ⊗≫ e ◁ cap ≫ (ρ_ e).hom = 𝟙 e)
    (h₂ : (ρ_ c).inv ≫ c ◁ si ⊗≫ cap ▷ c ≫ (λ_ c).hom = 𝟙 c)
    (hcap : c ◁ T.inv ≫ cap = (α_ c (braiding x x) e).inv ≫ C.inv ▷ e ≫ cap) :
    (saddleTurn ⟨s, si⟩).inv ≫ T.inv ▷ (c ≫ braiding x x) ≫ e ◁ C.inv = si := by
  have hT' := congrArg Iso.hom hT
  have key := BicatTwist.unit_invariant (T := T) (U := C.symm) (d := syllepsis x x)
    (by simpa [evBraidTwice] using hT') (κ := si) (ε := cap)
    (by
      calc _ = (λ_ e).hom ≫ ((λ_ e).inv ≫ si ▷ e ⊗≫ e ◁ cap ≫ (ρ_ e).hom) ≫ (ρ_ e).inv := by
            dsimp [leftZigzag]; bicategory
        _ = _ := by rw [h₁, Category.id_comp])
    (by
      calc _ = (ρ_ c).hom ≫ ((ρ_ c).inv ≫ c ◁ si ⊗≫ cap ▷ c ≫ (λ_ c).hom) ≫ (λ_ c).inv := by
            dsimp [rightZigzag]; bicategory
        _ = _ := by rw [h₂, Category.id_comp])
    (by rw [hcap]; simp)
  calc _ = (𝟙 _ ⊗≫ (syllepsis x x).hom ⊗≫ braiding x x ◁ (si ▷ braiding x x) ⊗≫
        T.inv ▷ (c ≫ braiding x x) ⊗≫ 𝟙 (e ≫ c ≫ braiding x x)) ≫ e ◁ C.inv := by
        dsimp only [saddleTurn, CellPair.inv]; bicategory
    _ = (si ≫ e ◁ C.symm.inv) ≫ e ◁ C.inv := by rw [key]
    _ = si := by
        rw [Category.assoc, ← Bicategory.whiskerLeft_comp, Iso.symm_inv, C.hom_inv_id]
        simp

omit hT in
/-- If turning fixes the saddle, the cup does not see which elbow is twisted. -/
theorem symmetryCup_of_invariant
    (hC : C ≪≫ whiskerRightIso C (braiding x x) = coevBraidTwice c)
    (s : e ≫ c ⟶ 𝟙 _) (si : 𝟙 _ ⟶ e ≫ c) (cup : 𝟙 unit ⟶ c ≫ e)
    (h₁ : (λ_ c).inv ≫ cup ▷ c ⊗≫ c ◁ s ≫ (ρ_ c).hom = 𝟙 c)
    (h₂ : (ρ_ e).inv ≫ e ◁ cup ⊗≫ s ▷ e ≫ (λ_ e).hom = 𝟙 e)
    (hs : (T.hom ▷ c ≫ (braiding x x ≫ e) ◁ C.hom) ≫ (saddleTurn ⟨s, si⟩).hom = s) :
    cup ≫ c ◁ T.hom = cup ≫ C.hom ▷ e ≫ (α_ c (braiding x x) e).hom := by
  let β := braiding x x
  refine BicatTwist.unit_twist_of_slide s cup T.hom C.hom h₁ h₂ ?_
  have hC' : C.hom ≫ C.hom ▷ β =
      (ρ_ c).inv ≫ c ◁ (syllepsis x x).hom ≫ (α_ c β β).inv := by
    simpa [coevBraidTwice] using congrArg Iso.hom hC
  symm
  calc _ = e ◁ C.hom ⊗≫
        ((T.hom ▷ c ≫ (β ≫ e) ◁ C.hom) ≫ (saddleTurn ⟨s, si⟩).hom) ▷ β ⊗≫ 𝟙 _ := by
        rw [hs]; bicategory
    _ = 𝟙 _ ⊗≫ (e ◁ C.hom ≫ T.hom ▷ (c ≫ β)) ⊗≫ (β ≫ e) ◁ C.hom ▷ β ⊗≫
        β ◁ s ▷ (β ≫ β) ⊗≫ (syllepsis x x).inv ▷ β ⊗≫ 𝟙 _ := by
        dsimp only [saddleTurn, CellPair.hom]; bicategory
    _ = T.hom ▷ c ⊗≫ (β ≫ e) ◁ (C.hom ≫ C.hom ▷ β) ⊗≫
        β ◁ s ▷ (β ≫ β) ⊗≫ (syllepsis x x).inv ▷ β ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = T.hom ▷ c ⊗≫ β ◁ ((e ≫ c) ◁ (syllepsis x x).hom ≫ s ▷ (β ≫ β)) ⊗≫
        (syllepsis x x).inv ▷ β ⊗≫ 𝟙 _ := by
        rw [hC']; bicategory
    _ = T.hom ▷ c ⊗≫ β ◁ s ⊗≫
        ((ρ_ β).inv ≫ β ◁ (syllepsis x x).hom ≫ (α_ _ _ _).inv ≫
          (syllepsis x x).inv ▷ β ≫ (λ_ _).hom) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = _ := by rw [(SymmetricMonoidalPresentation.braiding_syllepsis x x).1]; bicategory

end Saddles

end Twisted

end Canon.Bord2

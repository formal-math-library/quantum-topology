/-
Cells of families of cells as cells of paths with equal ends.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.PairLift
import Canon.FusionFieldTheory.Proofs.Boundary.TwistedFamily

/-!
# Families as the equaliser of the ends of paths

When families are a fibred equaliser of the two ends of paths and their cells are detected at
their values, the homotopy bicategory of families maps to that of paths with cells exactly those
with equal ends, compatibly with identities and composites.

## Main results

* `FusionFieldTheory.Boundary.isEndsEqualizer_cells`: **the equaliser.**
-/

open CategoryTheory Bicategory HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open Simplicial Opposite
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable
open FusionFieldTheory.Extension (homImage homImageComp homImageId)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

section Marked

universe u

variable {W W' W'' : SimplicialObject (SimplicialObject SSet.{u})} {S S' S'' : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'}
  {σ'' : W'' _⦋0⦌ ⟶ discreteSpace S''} {h : IsMarked σ} {h' : IsMarked σ'} {h'' : IsMarked σ''}

namespace Boundary

variable (F : MarkMap h h') (G : MarkMap h' h'') {H : MarkMap h h''}
  (e : MarkMapComposition.comp F G = H) {a b c : MarkedBicat h} {a₀ b₀ c₀ : MarkedBicat h''}
  (ha : G.pseudofunctor.obj (F.pseudofunctor.obj a) = a₀)
  (hb : G.pseudofunctor.obj (F.pseudofunctor.obj b) = b₀)
  (hc : G.pseudofunctor.obj (F.pseudofunctor.obj c) = c₀)
  (ha' : H.pseudofunctor.obj a = a₀) (hb' : H.pseudofunctor.obj b = b₀)
  (hc' : H.pseudofunctor.obj c = c₀)

/-- A named image along two maps. -/
abbrev twiceImage : (a ⟶ b) ⥤ (a₀ ⟶ b₀) :=
  homImage F.pseudofunctor (rfl : _ = F.pseudofunctor.obj a) (rfl : _ = F.pseudofunctor.obj b) ⋙
    homImage G.pseudofunctor ha hb

include e in
/-- Named images along two maps are those along their composite. -/
theorem twiceImage_obj (f : a ⟶ b) :
    (twiceImage F G ha hb).obj f = (homImage H.pseudofunctor ha' hb').obj f := by
  subst e ha hb
  rfl

include e in
/-- The named images of cells along two maps are those along their composite. -/
theorem twiceImage_map {f g : a ⟶ b} (α : f ⟶ g) :
    (twiceImage F G ha hb).map α =
      eqToHom (twiceImage_obj F G e ha hb ha' hb' f) ≫ (homImage H.pseudofunctor ha' hb').map α ≫
        eqToHom (twiceImage_obj F G e ha hb ha' hb' g).symm := by
  subst e ha hb
  exact (MarkMapComposition.cell_cell_comp F G α).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm

include e in
/-- The named images of the comparisons of identities. -/
theorem twiceImage_id :
    (homImage G.pseudofunctor ha ha).map (homImageId F.pseudofunctor rfl).hom ≫
        (homImageId G.pseudofunctor ha).hom =
      eqToHom (twiceImage_obj F G e ha ha ha' ha' (𝟙 a)) ≫
        (homImageId H.pseudofunctor ha').hom := by
  subst e ha
  exact (MarkMapComposition.cell_idCell_comp F G a).trans (Category.id_comp _).symm

include e in
/-- The named images of the comparisons of composites. -/
theorem twiceImage_comp (f : a ⟶ b) (g : b ⟶ c) :
    (homImage G.pseudofunctor ha hc).map (homImageComp F.pseudofunctor rfl rfl rfl f g).hom ≫
        (homImageComp G.pseudofunctor ha hb hc _ _).hom ≫
          eqToHom (twiceImage_obj F G e ha hb ha' hb' f) ▷ _ ≫
            _ ◁ eqToHom (twiceImage_obj F G e hb hc hb' hc' g) =
      eqToHom (twiceImage_obj F G e ha hc ha' hc' (f ≫ g)) ≫
        (homImageComp H.pseudofunctor ha' hb' hc' f g).hom := by
  subst e ha hb hc
  refine Eq.trans ?_ ((MarkMapComposition.cell_compCell_comp F G f g).trans
    (Category.id_comp _).symm)
  refine congrArg (_ ≫ ·) ?_
  exact (congrArg (_ ≫ ·) ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans
    ((Category.id_comp _).trans (whiskerLeft_id _ _)))).trans (Category.comp_id _)


variable {G₀ : Fin 2 → MarkMap h' h''} (e₀ : ∀ i, MarkMapComposition.comp F (G₀ i) = H)

include e₀ in
/-- The two ends of a mark of families are its value. -/
theorem obj_ends (i : Fin 2) (a : MarkedBicat h) :
    (G₀ i).pseudofunctor.obj (F.pseudofunctor.obj a) = H.pseudofunctor.obj a :=
  congrArg (fun M : MarkMap h h'' => M.pseudofunctor.obj a) (e₀ i)

/-- The named images of a 1-morphism at the two ends agree. -/
theorem twiceImage_obj_ends {a b : MarkedBicat h} (f : a ⟶ b) :
    (twiceImage F (G₀ 0) (obj_ends F e₀ 0 a) (obj_ends F e₀ 0 b)).obj f =
      (twiceImage F (G₀ 1) (obj_ends F e₀ 1 a) (obj_ends F e₀ 1 b)).obj f :=
  (twiceImage_obj F _ (e₀ 0) _ _ rfl rfl f).trans (twiceImage_obj F _ (e₀ 1) _ _ rfl rfl f).symm

/-- **Maps of marked spaces.** Two maps after one with one composite read identities, composites
and cells in the same way, so one only has to lift cells with equal ends and detect cells. -/
theorem isEndsEqualizer_markMap
    (hlift : ∀ {a b : MarkedBicat h} {f g : a ⟶ b}
      (γ : (homImage F.pseudofunctor rfl rfl).obj f ⟶ (homImage F.pseudofunctor rfl rfl).obj g),
      SameEnds (homImage (G₀ 0).pseudofunctor (obj_ends F e₀ 0 a) (obj_ends F e₀ 0 b))
        (homImage (G₀ 1).pseudofunctor (obj_ends F e₀ 1 a) (obj_ends F e₀ 1 b))
        (eqToIso (twiceImage_obj_ends F e₀ f)) (eqToIso (twiceImage_obj_ends F e₀ g)) γ →
      ∃ α : f ⟶ g, (homImage F.pseudofunctor rfl rfl).map α = γ)
    (hfaith : ∀ a b : MarkedBicat h,
      (homImage F.pseudofunctor (rfl : F.pseudofunctor.obj a = _)
        (rfl : F.pseudofunctor.obj b = _)).Faithful) :
    IsEndsEqualizer F.pseudofunctor (fun i => (G₀ i).pseudofunctor)
      (r := F.pseudofunctor.obj) (x := H.pseudofunctor.obj) (fun _ => rfl) (obj_ends F e₀) where
  obj f := twiceImage_obj_ends F e₀ f
  cell {a b f g} α := by
    have h0 := twiceImage_map F (G₀ 0) (e₀ 0) (obj_ends F e₀ 0 a) (obj_ends F e₀ 0 b) rfl rfl α
    have h1 := twiceImage_map F (G₀ 1) (e₀ 1) (obj_ends F e₀ 1 a) (obj_ends F e₀ 1 b) rfl rfl α
    simp only [twiceImage, Functor.comp_map] at h0 h1
    simp [SameEnds, pathOf, endOf', h0, h1]
  id a := by
    have h0 := twiceImage_id F (G₀ 0) (e₀ 0) (obj_ends F e₀ 0 a) rfl
    have h1 := twiceImage_id F (G₀ 1) (e₀ 1) (obj_ends F e₀ 1 a) rfl
    simp only [SameEnds, pathOf, endOf', Iso.trans_hom, Iso.symm_hom, eqToIso.hom]
    rw [← Category.assoc, h0, Category.assoc, ← cancel_mono (homImageId (G₀ 1).pseudofunctor
      (obj_ends F e₀ 1 a)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, h1, eqToHom_trans_assoc]
  comp {a b c} f g := by
    have h0 := twiceImage_comp F (G₀ 0) (e₀ 0) (obj_ends F e₀ 0 a) (obj_ends F e₀ 0 b)
      (obj_ends F e₀ 0 c) rfl rfl rfl f g
    have h1 := twiceImage_comp F (G₀ 1) (e₀ 1) (obj_ends F e₀ 1 a) (obj_ends F e₀ 1 b)
      (obj_ends F e₀ 1 c) rfl rfl rfl f g
    simp only [SameEnds, pathOf, endOf', Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, eqToIso.hom]
    rw [← cancel_mono (homImageComp (G₀ 1).pseudofunctor (obj_ends F e₀ 1 a) (obj_ends F e₀ 1 b)
      (obj_ends F e₀ 1 c) _ _).hom,
      ← cancel_mono (eqToHom (twiceImage_obj F (G₀ 1) (e₀ 1) (obj_ends F e₀ 1 a)
        (obj_ends F e₀ 1 b) rfl rfl f) ▷ _),
      ← cancel_mono (_ ◁ eqToHom (twiceImage_obj F (G₀ 1) (e₀ 1) (obj_ends F e₀ 1 b)
        (obj_ends F e₀ 1 c) rfl rfl g))]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [h1, eqToHom_trans_assoc, ← h0]
    simp only [← comp_whiskerRight_assoc, ← whiskerLeft_comp, eqToHom_trans,
      whisker_exchange_assoc]
  lift γ hγ := hlift γ hγ
  faithful a b := hfaith a b

/-- Lifting cells with equal ends between named images gives it between the images. -/
theorem exists_cell_of_named {a b : MarkedBicat h} {a₁ b₁ : MarkedBicat h'}
    {a₂ b₂ : MarkedBicat h''} (ha : F.pseudofunctor.obj a = a₁) (hb : F.pseudofunctor.obj b = b₁)
    (ga : ∀ i, (G₀ i).pseudofunctor.obj a₁ = a₂) (gb : ∀ i, (G₀ i).pseudofunctor.obj b₁ = b₂)
    {f g : a ⟶ b}
    (key : ∀ γ : (homImage F.pseudofunctor ha hb).obj f ⟶ (homImage F.pseudofunctor ha hb).obj g,
      ∀ (e : ∀ f, (homImage (G₀ 0).pseudofunctor (ga 0) (gb 0)).obj
          ((homImage F.pseudofunctor ha hb).obj f) =
        (homImage (G₀ 1).pseudofunctor (ga 1) (gb 1)).obj
          ((homImage F.pseudofunctor ha hb).obj f)),
      (homImage (G₀ 0).pseudofunctor (ga 0) (gb 0)).map γ ≫ eqToHom (e g) =
        eqToHom (e f) ≫ (homImage (G₀ 1).pseudofunctor (ga 1) (gb 1)).map γ →
      ∃ α : f ⟶ g, (homImage F.pseudofunctor ha hb).map α = γ)
    (γ : (homImage F.pseudofunctor rfl rfl).obj f ⟶ (homImage F.pseudofunctor rfl rfl).obj g)
    (h₁ : SameEnds (homImage (G₀ 0).pseudofunctor (obj_ends F e₀ 0 a) (obj_ends F e₀ 0 b))
      (homImage (G₀ 1).pseudofunctor (obj_ends F e₀ 1 a) (obj_ends F e₀ 1 b))
      (eqToIso (twiceImage_obj_ends F e₀ f)) (eqToIso (twiceImage_obj_ends F e₀ g)) γ) :
    ∃ α : f ⟶ g, (homImage F.pseudofunctor rfl rfl).map α = γ := by
  subst ha hb
  obtain rfl : a₂ = H.pseudofunctor.obj a := (ga 0).symm.trans (obj_ends F e₀ 0 a)
  obtain rfl : b₂ = H.pseudofunctor.obj b := (gb 0).symm.trans (obj_ends F e₀ 0 b)
  simp only [SameEnds, eqToIso.hom] at h₁
  exact key γ (twiceImage_obj_ends F e₀) h₁

include e₀ in
/-- Detection of cells passes from named images along the composite. -/
theorem faithful_of_twiceImage {a b : MarkedBicat h}
    [(homImage H.pseudofunctor (rfl : H.pseudofunctor.obj a = _)
      (rfl : H.pseudofunctor.obj b = _)).Faithful] :
    (homImage F.pseudofunctor (rfl : F.pseudofunctor.obj a = _)
      (rfl : F.pseudofunctor.obj b = _)).Faithful := by
  refine ⟨fun {f g α β} he => ?_⟩
  have hα := twiceImage_map F _ (e₀ 0) (obj_ends F e₀ 0 a) (obj_ends F e₀ 0 b) rfl rfl α
  have hβ := twiceImage_map F _ (e₀ 0) (obj_ends F e₀ 0 a) (obj_ends F e₀ 0 b) rfl rfl β
  simp only [twiceImage, Functor.comp_map] at hα hβ
  rw [he, hβ, cancel_epi, cancel_mono] at hα
  exact ((homImage H.pseudofunctor rfl rfl).map_injective hα).symm

/-- The detection passes to named images. -/
theorem faithful_of_named {a b : MarkedBicat h} {a₀ b₀ : MarkedBicat h''}
    (ha : H.pseudofunctor.obj a = a₀) (hb : H.pseudofunctor.obj b = b₀)
    (hf : (homImage H.pseudofunctor ha hb).Faithful) :
    (homImage H.pseudofunctor (rfl : H.pseudofunctor.obj a = _)
      (rfl : H.pseudofunctor.obj b = _)).Faithful := by
  subst ha hb
  exact hf

/-- **Maps of marked spaces between named objects.** When the objects of the source are named and
so are their images, one only has to lift cells with equal ends between named images and to detect
cells along the composite. -/
theorem isEndsEqualizer_of_named {A : Type*} {P : A → MarkedBicat h} (hP : Function.Surjective P)
    {Q : A → MarkedBicat h'} {R : A → MarkedBicat h''} {g₀ g₁ : MarkMap h' h''}
    (hg₀ : G₀ 0 = g₀) (hg₁ : G₀ 1 = g₁) (hQ : ∀ x, F.pseudofunctor.obj (P x) = Q x)
    (hR₀ : ∀ x, g₀.pseudofunctor.obj (Q x) = R x) (hR₁ : ∀ x, g₁.pseudofunctor.obj (Q x) = R x)
    (key : ∀ {x y} {f g : P x ⟶ P y}
      (γ : (homImage F.pseudofunctor (hQ x) (hQ y)).obj f ⟶
        (homImage F.pseudofunctor (hQ x) (hQ y)).obj g)
      (e : ∀ f, (homImage g₀.pseudofunctor (hR₀ x) (hR₀ y)).obj
          ((homImage F.pseudofunctor (hQ x) (hQ y)).obj f) =
        (homImage g₁.pseudofunctor (hR₁ x) (hR₁ y)).obj
          ((homImage F.pseudofunctor (hQ x) (hQ y)).obj f)),
      (homImage g₀.pseudofunctor (hR₀ x) (hR₀ y)).map γ ≫ eqToHom (e g) =
        eqToHom (e f) ≫ (homImage g₁.pseudofunctor (hR₁ x) (hR₁ y)).map γ →
      ∃ α : f ⟶ g, (homImage F.pseudofunctor (hQ x) (hQ y)).map α = γ)
    (hfaith : ∀ a b : MarkedBicat h, (homImage H.pseudofunctor
      (rfl : H.pseudofunctor.obj a = _) (rfl : H.pseudofunctor.obj b = _)).Faithful) :
    IsEndsEqualizer F.pseudofunctor (fun i => (G₀ i).pseudofunctor)
      (r := F.pseudofunctor.obj) (x := H.pseudofunctor.obj) (fun _ => rfl) (obj_ends F e₀) := by
  subst hg₀ hg₁
  refine isEndsEqualizer_markMap F e₀ (fun {a b} {f g} γ h => ?_) fun a b => ?_
  · obtain ⟨x, rfl⟩ := hP a
    obtain ⟨y, rfl⟩ := hP b
    exact exists_cell_of_named F e₀ (hQ x) (hQ y) (Fin.forall_fin_two.2 ⟨hR₀ x, hR₁ x⟩)
      (Fin.forall_fin_two.2 ⟨hR₀ y, hR₁ y⟩) (fun γ' e' h' => key γ' e' h') γ h
  · have := hfaith a b
    exact faithful_of_twiceImage F e₀

end Boundary

end Marked

namespace Boundary

variable {n : ℕ} {XK XI X : NUpleSimplicialSpace.{0} (n + 2)} (hXK : IsCompleteNFoldSegal XK)
  (hXI : IsCompleteNFoldSegal XI) (hX : IsCompleteNFoldSegal X) (r : XK ⟶ XI)
  (E : Fin 2 → (XI ⟶ X)) (B : XK ⟶ X) (hB : ∀ i, r ≫ E i = B)

include hB in
/-- The maps of marked spaces compose. -/
theorem comp_cellsMarkMap_ends (i : Fin 2) :
    MarkMapComposition.comp (cellsMarkMap hXK hXI r) (cellsMarkMap hXI hX (E i)) =
      cellsMarkMap hXK hX B :=
  (comp_cellsMarkMap hXK hXI hX r (E i)).trans (congrArg (cellsMarkMap hXK hX) (hB i))

/-- Equal ends of a cell named along two functors, read along a third. -/
theorem eq_of_equal_ends {D T S : Type*} [Category D] [Category T] [Category S]
    {G₀ G₁ : D ⥤ T} {A : S ⥤ T} {P Q P' Q' : D} {γ : P ⟶ Q} {γ' : P' ⟶ Q'} {eP : P = P'}
    {eQ : Q = Q'} (hγ : γ = eqToHom eP ≫ γ' ≫ eqToHom eQ.symm) {s t : S} {u₀ u₁ : s ⟶ t}
    {a₀ : G₀.obj P' = A.obj s} {b₀ : A.obj t = G₀.obj Q'} {a₁ : G₁.obj P' = A.obj s}
    {b₁ : A.obj t = G₁.obj Q'} (h₀ : G₀.map γ' = eqToHom a₀ ≫ A.map u₀ ≫ eqToHom b₀)
    (h₁ : G₁.map γ' = eqToHom a₁ ≫ A.map u₁ ≫ eqToHom b₁) {e : G₀.obj P = G₁.obj P}
    {e' : G₀.obj Q = G₁.obj Q} (h : G₀.map γ ≫ eqToHom e' = eqToHom e ≫ G₁.map γ)
    (hA : Function.Injective (A.map : (s ⟶ t) → _)) : u₀ = u₁ := by
  subst eP eQ hγ
  apply hA
  simp only [Functor.map_comp, eqToHom_map, h₀, h₁] at h
  simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, cancel_epi, cancel_mono] using h

variable (hr : ∀ j, IsFibredEqualizer (r.app j) ((E 0).app j) ((E 1).app j))

include hr hB in
/-- A cell of paths with equal ends between the paths of two families comes from one. -/
theorem exists_cell_of_ends {x y : XK.Obj} (p q : (XK.homSpace x y).Obj)
    (γ : (cellsHom hXK hXI r (rfl : _ = objMap r x) (rfl : _ = objMap r y)).obj (arr hXK p) ⟶
      (cellsHom hXK hXI r (rfl : _ = objMap r x) (rfl : _ = objMap r y)).obj (arr hXK q))
    (e : ∀ f, (cellsHom hXI hX (E 0) (objMap_restrict r E B hB 0 x)
        (objMap_restrict r E B hB 0 y)).obj
          ((cellsHom hXK hXI r rfl rfl).obj f) =
      (cellsHom hXI hX (E 1) (objMap_restrict r E B hB 1 x) (objMap_restrict r E B hB 1 y)).obj
          ((cellsHom hXK hXI r rfl rfl).obj f))
    (h : (cellsHom hXI hX (E 0) (objMap_restrict r E B hB 0 x)
        (objMap_restrict r E B hB 0 y)).map γ ≫ eqToHom (e _) =
      eqToHom (e _) ≫ (cellsHom hXI hX (E 1) (objMap_restrict r E B hB 1 x)
        (objMap_restrict r E B hB 1 y)).map γ) :
    ∃ α : arr hXK p ⟶ arr hXK q, (cellsHom hXK hXI r rfl rfl).map α = γ := by
  let rp := fun z : (XK.homSpace x y).Obj => objMap (homSpaceMapOfEq r rfl rfl) z
  let v := fun z : (XK.homSpace x y).Obj => objMap (homSpaceMapOfEq B rfl rfl) z
  have eK : ∀ z, (cellsHom hXK hXI r rfl rfl).obj (arr hXK z) = arr hXI (rp z) :=
    fun z => cellsHom_obj_arr hXK hXI r rfl rfl z
  have o : ∀ i z, objMap (homSpaceMapOfEq (E i) (objMap_restrict r E B hB i x)
      (objMap_restrict r E B hB i y)) (rp z) = v z := fun i z =>
    objMap_homSpaceMapOfEq_of_comp_eq r (E i) (hB i) rfl rfl _ _ _ _ z
  obtain ⟨φ, hφ⟩ := (arrFunctor hXI _ _).map_surjective (X := hoCat.mk (rp p))
    (Y := hoCat.mk (rp q)) (eqToHom (eK p).symm ≫ γ ≫ eqToHom (eK q))
  have hγ : γ = eqToHom (eK p) ≫ (arrFunctor hXI _ _).map φ ≫ eqToHom (eK q).symm := by
    rw [hφ]
    simp
  let G := fun i => cellsHom hXI hX (E i) (objMap_restrict r E B hB i x)
    (objMap_restrict r E B hB i y)
  have hG : ∀ i, (G i).map ((arrFunctor hXI _ _).map φ) =
      eqToHom ((cellsHom_obj_arr hXI hX (E i) _ _ (rp p)).trans (congrArg (arr hX) (o i p))) ≫
        (arrFunctor hX _ _).map ((eqToIso (congrArg hoCat.mk (o i p))).homCongr
          (eqToIso (congrArg hoCat.mk (o i q)))
          ((hoCat.map (homSpaceMapOfEq (E i) (objMap_restrict r E B hB i x)
            (objMap_restrict r E B hB i y))).map φ)) ≫
          eqToHom ((cellsHom_obj_arr hXI hX (E i) _ _ (rp q)).trans
            (congrArg (arr hX) (o i q))).symm :=
    fun i => (cellsHom_map_eq_iff hXI hX (E i) _ _ (o i p) (o i q) φ _).2 rfl
  have hu := eq_of_equal_ends (eP := eK p) (eQ := eK q) hγ (hG 0) (hG 1) h
    (arrFunctor hX _ _).map_injective
  obtain ⟨ψ, hψ⟩ := exists_map_eq_of_equalized_complete
    (isFibredEqualizer_homSpaceMapOfEq hr (x := x) (y := y) (x' := objMap r x)
      (y' := objMap r y) rfl rfl (objMap_restrict r E B hB 0 x) (objMap_restrict r E B hB 0 y)
      (objMap_restrict r E B hB 1 x) (objMap_restrict r E B hB 1 y))
    (isCompleteSegalSpace_zeroSlice (isCompleteNFoldSegal_homSpace hXI _ _)).1
    (rfl : _ = rp p) (rfl : _ = rp q)
    (o 0 p) (o 0 q) (o 1 p) (o 1 q) (isCompleteNFoldSegal_homSpace hX _ _) φ hu
  refine ⟨(arrFunctor hXK _ _).map ψ, ?_⟩
  rw [hγ]
  refine (cellsHom_map_eq_iff hXK hXI r rfl rfl (rfl : _ = rp p) (rfl : _ = rp q) ψ φ).2 ?_
  exact hψ

/-- Cells are detected by their images when classes of arrows are. -/
theorem faithful_homImage_cells
    [∀ x y : XK.Obj, (hoCat.map (homSpaceMapOfEq B (x := x) (y := y) rfl rfl)).Faithful]
    (a b : MarkedBicat (isMarked_cells hXK)) :
    (homImage (cellsMarkMap hXK hX B).pseudofunctor (rfl : _ = _)
      (rfl : _ = _) : (a ⟶ b) ⥤ _).Faithful := by
  obtain ⟨x, rfl⟩ := pt_surjective hXK a
  obtain ⟨y, rfl⟩ := pt_surjective hXK b
  have key : (cellsHom hXK hX B (rfl : objMap B x = _) (rfl : objMap B y = _)).Faithful := by
    refine ⟨fun {f g α β} he => ?_⟩
    obtain ⟨p, rfl⟩ := exists_arrFunctor_obj_eq hXK x y f
    obtain ⟨q, rfl⟩ := exists_arrFunctor_obj_eq hXK x y g
    obtain ⟨α, rfl⟩ := (arrFunctor hXK x y).map_surjective α
    obtain ⟨β, rfl⟩ := (arrFunctor hXK x y).map_surjective β
    have h := fun θ => (cellsHom_map_eq_iff hXK hX B rfl rfl (rfl : objMap _ p = _)
      (rfl : objMap _ q = _) θ ((hoCat.map (homSpaceMapOfEq B rfl rfl)).map β))
    have hβ := (h β).2 (by simp [Iso.homCongr]; rfl)
    exact congrArg _ ((hoCat.map _).map_injective (((Category.id_comp _).trans
      (Category.comp_id _)).symm.trans ((h α).1 (he.trans hβ))))
  exact faithful_of_named _ _ key

include hr hB in
/-- **Families are the equaliser.** The homotopy bicategory of families is the equaliser of the
ends of paths, when their cells are detected at their values. -/
theorem isEndsEqualizer_cells
    (e : ∀ i, MarkMapComposition.comp (cellsMarkMap hXK hXI r) (cellsMarkMap hXI hX (E i)) =
      cellsMarkMap hXK hX B)
    [∀ x y : XK.Obj, (hoCat.map (homSpaceMapOfEq B (x := x) (y := y) rfl rfl)).Faithful] :
    IsEndsEqualizer (cellsMarkMap hXK hXI r).pseudofunctor
      (fun i => (cellsMarkMap hXI hX (E i)).pseudofunctor)
      (r := (cellsMarkMap hXK hXI r).pseudofunctor.obj)
      (x := (cellsMarkMap hXK hX B).pseudofunctor.obj)
      (fun _ => rfl)
      (obj_ends (cellsMarkMap hXK hXI r) e) := by
  refine isEndsEqualizer_of_named _ e (pt_surjective hXK) rfl rfl
    (fun _ => obj_cellsMarkMap hXK hXI r rfl)
    (fun x => obj_cellsMarkMap hXI hX (E 0) (objMap_restrict r E B hB 0 x))
    (fun x => obj_cellsMarkMap hXI hX (E 1) (objMap_restrict r E B hB 1 x))
    (fun {x y f g} γ e' h' => ?_) (faithful_homImage_cells hXK hX B)
  obtain ⟨p, rfl⟩ := exists_arrFunctor_obj_eq hXK x y f
  obtain ⟨q, rfl⟩ := exists_arrFunctor_obj_eq hXK x y g
  exact exists_cell_of_ends hXK hXI hX r E B hB hr p q γ e' h'

end Boundary

end FusionFieldTheory

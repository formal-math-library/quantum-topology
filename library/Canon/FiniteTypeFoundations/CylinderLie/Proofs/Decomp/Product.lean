/-
The product part of a plat is seen only through its class.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.AbsorbRows
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.ReadMaps
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.CapArcs
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.WordTensor
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.HookIdentity

/-!
# The product part of a plat

Let a morphism `V` of the ends of the product stand between two pure braids of the legs of the
ends and of the leaves, the leaves under caps with readings.  Rows of clasps cut the plug of a slot
cap into words which present classes, `V` standing alone in one of them beside hooks.  So the
classes of the plug depend on `V` only through the class which it presents.

## Main definitions

* `FiniteTypeFoundations.productPlat`: `V` between the braids, and the caps.
* `FiniteTypeFoundations.PresentsMap`: presenting at objects with the signs of pairs.

## Main results

* `FiniteTypeFoundations.presentsHom_plug`: a plug presents the composite with the slot cap.
* `FiniteTypeFoundations.plug_product_congr`: only the class of `V` matters.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat Braid
open Autonomous.WordCat (Slab IsPath)
open FiniteTypeFoundations.LinkedRings

noncomputable section

namespace FiniteTypeFoundations

variable {g f h k n : ℕ}

/-- A morphism of any two objects presents a class. -/
abbrev PresentsMap {X Y : RibbonCat} (φ : X ⟶ Y) (x : CobordismClass g f) : Prop :=
  PresentsHom (v := signsOf X) (u := signsOf Y) φ x

/-- A morphism presents one class. -/
theorem PresentsMap.unique {X Y : RibbonCat} {φ : X ⟶ Y} {x y : CobordismClass g f}
    (hx : PresentsMap φ x) (hy : PresentsMap φ y) : x = y := by
  obtain ⟨W, _, e, hW⟩ := hx
  obtain ⟨W', _, e', hW'⟩ := hy
  exact hW.eq_of_ofWord_eq hW' fun _ _ => e.trans e'.symm

/-- Equal objects do not matter. -/
theorem PresentsMap.cast {X X' Y Y' : RibbonCat} {φ : X ⟶ Y} {x : CobordismClass g f}
    (hx : PresentsMap φ x) (e : X' = X) (e' : Y = Y') :
    PresentsMap (eqToHom e ≫ φ ≫ eqToHom e') x := by
  subst e e'
  simpa using hx

/-- Morphisms compose through a row of clasps. -/
theorem PresentsMap.comp_clasp {X M Y : RibbonCat} (hX : signsOf X = pairSigns f)
    (hM : signsOf M = pairSigns g) (hY : signsOf Y = pairSigns h) {φ : M ⟶ Y} {ψ : X ⟶ M}
    {T : M ⟶ M} (hT : ∃ p : IsPath (signsOf M) (claspSlabs g) (signsOf M),
      (show M ⟶ M from ofWord _ p) = T)
    {x : CobordismClass h g} {y : CobordismClass g f} (hx : PresentsMap φ x)
    (hy : PresentsMap ψ y) : PresentsMap (ψ ≫ T ≫ φ) (CobordismClass.comp x y) := by
  obtain rfl : X = ofList (pairSigns f) := hX
  obtain rfl : M = ofList (pairSigns g) := hM
  obtain rfl : Y = ofList (pairSigns h) := hY
  obtain ⟨p, rfl⟩ := hT
  obtain ⟨Wx, px, rfl, hWx⟩ := hx
  obtain ⟨Wy, py, rfl, hWy⟩ := hy
  exact ⟨_, (py.append p).append px, by
    rw [ofWord_append (py.append p) px, ofWord_append py p]
    exact Category.assoc _ _ _, hWx.comp_class hWy⟩

/-- Morphisms side by side present the juxtaposition. -/
theorem PresentsMap.tensor {X Y Z U : RibbonCat} (hX : signsOf X = pairSigns f)
    (hY : signsOf Y = pairSigns g) (hZ : signsOf Z = pairSigns k) (hU : signsOf U = pairSigns h)
    {φ : X ⟶ Y} {ψ : Z ⟶ U} {x : LagrangianClass g f} {y : LagrangianClass h k}
    (hx : PresentsMap φ x.1) (hy : PresentsMap ψ y.1) :
    PresentsMap (φ ⊗ₘ ψ) (LagrangianClass.tensor x y).1 := by
  obtain rfl : X = ofList (pairSigns f) := hX
  obtain rfl : Y = ofList (pairSigns g) := hY
  obtain rfl : Z = ofList (pairSigns k) := hZ
  obtain rfl : U = ofList (pairSigns h) := hU
  obtain ⟨Wx, px, rfl, hWx⟩ := hx
  obtain ⟨Wy, py, rfl, hWy⟩ := hy
  have px' : IsPath (pairSigns f) Wx (pairSigns g) := px
  have py' : IsPath (pairSigns k) Wy (pairSigns h) := py
  have p₁ := py'.addLeft (pairSigns f)
  have p₂ := px'.addRight (pairSigns h)
  have hw := hWx.tensor (x := x) (y := y) hWy
  rw [pairSigns_add, pairSigns_add] at hw
  refine ⟨_, p₁.append p₂, ?_, hw⟩
  refine (ofWord_append p₁ p₂).trans ?_
  exact (MonoidalCategory.tensorHom_def' (ofWord Wx px') (ofWord Wy py')).symm

/-- The signs of a row of arcs. -/
theorem signsOf_arcsObj (n : ℕ) : signsOf (arcsObj (pt true) (pt false) n) = pairSigns n :=
  arcsObj_eq_ofList n

/-- The signs of two rows of arcs. -/
theorem signsOf_arcsObj_tensor (g n : ℕ) :
    signsOf (arcsObj (pt true) (pt false) g ⊗ arcsObj (pt true) (pt false) n) =
      pairSigns (g + n) := by
  rw [pairSigns_add, arcsObj_eq_ofList, arcsObj_eq_ofList]
  rfl

/-- A row of clasped arcs is the word of the row of clasps. -/
theorem ofWord_claspSlabs_arcs (n : ℕ) :
    ∃ p : IsPath (signsOf (arcsObj (pt true) (pt false) n)) (claspSlabs n)
      (signsOf (arcsObj (pt true) (pt false) n)),
      (show arcsObj (pt true) (pt false) n ⟶ _ from ofWord _ p) =
        claspMany (cup true) (cap' true) n := by
  refine ⟨(signsOf_arcsObj n).symm ▸ isPath_claspSlabs n, ?_⟩
  rw [CylinderLie.ofWord_cast (signsOf_arcsObj n) (signsOf_arcsObj n) _ (isPath_claspSlabs n),
    ofWord_claspSlabs, claspMany_eq_claspLine, arcsIso_hom, arcsIso_inv]
  rfl

/-- Rows of clasps side by side are the word of one row. -/
theorem exists_claspSlabs_tensor {X Y : RibbonCat} (hX : signsOf X = pairSigns g)
    (hY : signsOf Y = pairSigns n) {T : X ⟶ X} {U : Y ⟶ Y}
    (hT : ∃ p : IsPath (signsOf X) (claspSlabs g) (signsOf X), (show X ⟶ X from ofWord _ p) = T)
    (hU : ∃ p : IsPath (signsOf Y) (claspSlabs n) (signsOf Y), (show Y ⟶ Y from ofWord _ p) = U) :
    ∃ p : IsPath (signsOf (X ⊗ Y)) (claspSlabs (g + n)) (signsOf (X ⊗ Y)),
      (show X ⊗ Y ⟶ X ⊗ Y from ofWord _ p) = T ⊗ₘ U := by
  obtain rfl : X = ofList (pairSigns g) := hX
  obtain rfl : Y = ofList (pairSigns n) := hY
  obtain ⟨pg, rfl⟩ := hT
  obtain ⟨pn, rfl⟩ := hU
  have p₁ := pn.addLeft (pairSigns g)
  have p₂ := pg.addRight (pairSigns n)
  have p : IsPath (pairSigns g ++ pairSigns n)
      ((claspSlabs n).map (Slab.addLeft (pairSigns g)) ++
        (claspSlabs g).map (Slab.addRight (pairSigns n)))
      (pairSigns g ++ pairSigns n) := p₁.append p₂
  refine ⟨(claspSlabs_add g n).symm ▸ p, (ofWord_congr (claspSlabs_add g n) _ p).trans ?_⟩
  refine (ofWord_append p₁ p₂).trans ?_
  exact (MonoidalCategory.tensorHom_def' (ofWord _ pg) (ofWord _ pn)).symm

/-- A morphism read from the bottom arcs to the top arcs presents a class. -/
theorem exists_presentsMap_of_reads {X Y : RibbonCat} (hX : signsOf X = pairSigns f)
    (hY : signsOf Y = pairSigns g) {φ : X ⟶ Y} {A B : List (ArcIndex g f × Bool)}
    (h : ReadsMap φ A B)
    (hB : B = pairEnds ((List.finRange g).map Sum.inl))
    (hA : A = pairEnds ((List.finRange f).map Sum.inr) := by rfl) :
    ∃ z : CobordismClass g f, PresentsMap φ z := by
  obtain rfl : X = ofList (pairSigns f) := hX
  obtain rfl : Y = ofList (pairSigns g) := hY
  exact (hA ▸ hB ▸ h).exists_presentsHom

/-- A row of hooks presents the identity. -/
theorem presentsMap_gadgets : ∀ n,
    PresentsMap (tensorMany (bandGadget (cup true) (cap' true) :
      pt true ⊗ pt false ⟶ pt true ⊗ pt false) n) (idClass n).1
  | 0 => ⟨[], rfl, ofWord_nil _, presentsWord_nil⟩
  | n + 1 => by
    have e : bandGadget (cup true) (cap' true) =
        hookPlatArcs (RibbonCat.cup true) (cap' true) (s := pt true) (s' := pt false) := by
      rw [← cups_hookArcs]
      simp only [hookPlatArcs, LinkedRings.hookArcs]
      monoidal
    have h₁ : PresentsMap (bandGadget (cup true) (cap' true) :
        pt true ⊗ pt false ⟶ pt true ⊗ pt false) (idClass 1).1 :=
      ⟨_, isPath_hookPlat, ofWord_hookPlat.trans e.symm, presentsWord_hook⟩
    have h := h₁.tensor rfl rfl (signsOf_arcsObj n) (signsOf_arcsObj n) (x := idClass 1)
      (y := idClass n) (presentsMap_gadgets n)
    rw [show (LagrangianClass.tensor (idClass 1) (idClass n)).1 = (idClass (1 + n)).1 from
      CobordismClass.tensor_mk (Cobordism.isTensor_identity 1 n)] at h
    have key : ∀ m, 1 + n = m → PresentsMap ((bandGadget (cup true) (cap' true) :
        pt true ⊗ pt false ⟶ pt true ⊗ pt false) ⊗ₘ
          tensorMany (bandGadget (cup true) (cap' true) :
            pt true ⊗ pt false ⟶ pt true ⊗ pt false) n) (idClass m).1 := by
      rintro m rfl
      exact h
    exact key (n + 1) (Nat.add_comm 1 n)

/-- The plug of a slot cap is a morphism which presents it, clasped. -/
theorem exists_presentsMap_clasped {c : ↥(PureBraidGroup n)} {Xc : LagrangianClass n 0}
    (hX : IsSlotCap ↑c Xc) :
    ∃ q : 𝟙_ RibbonCat ⟶ arcsObj (pt true) (pt false) n, PresentsMap (X := 𝟙_ RibbonCat) q Xc.1 ∧
      clasped (cup true) (cap' true) n (braidMap (List.replicate n (pt true))
        List.length_replicate c) = q ≫ claspMany (cup true) (cap' true) n := by
  obtain ⟨u, hu, hX⟩ := hX
  rw [IsPlatClass, ← capWord, platSlabs_zero] at hX
  have hu' : BraidGroup.mk n (FreeGroup.mk u) ∈ PureBraidGroup n := hu ▸ c.2
  have pc := isPath_capWord hu'
  have h0 : PresentsMap (X := 𝟙_ RibbonCat) (Y := ofList (pairSigns n)) (ofWord _ pc) Xc.1 :=
    ⟨_, pc, rfl, hX⟩
  refine ⟨ofWord _ pc ≫ (arcsIso n).inv, ?_, ?_⟩
  · have h1 := h0.cast rfl (arcsObj_eq_ofList n).symm
    rw [arcsIso_inv]
    simpa using h1
  · have hb : braidMap (List.replicate n (pt true)) List.length_replicate c =
        wordMap (positions u) (List.replicate n (pt true)) := by
      rw [show c = ⟨_, hu'⟩ from Subtype.ext hu.symm, braidMap, bandsHom_mk]
    have h2 := ofWord_capWord_claspSlabs hu' (pc.append (isPath_claspSlabs n))
    rw [ofWord_append pc (isPath_claspSlabs n), ofWord_claspSlabs] at h2
    rw [hb, clasped]
    refine (cancel_mono (arcsIso n).hom).1 (h2.symm.trans ?_)
    simp [claspMany_eq_claspLine]
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _))).symm

/-- A morphism beside a slot cap presents the juxtaposition. -/
theorem PresentsMap.tensor_cap {X Y : RibbonCat} (hX : signsOf X = pairSigns f)
    (hY : signsOf Y = pairSigns g) {φ : X ⟶ Y} {e : LagrangianClass g f}
    {Xc : LagrangianClass n 0} {q : 𝟙_ RibbonCat ⟶ arcsObj (pt true) (pt false) n}
    (hφ : PresentsMap φ e.1) (hq : PresentsMap (X := 𝟙_ RibbonCat) q Xc.1) :
    PresentsMap ((ρ_ X).inv ≫ (φ ⊗ₘ q)) (LagrangianClass.tensor e Xc).1 := by
  have h := (hφ.tensor (Z := 𝟙_ RibbonCat) hX hY (k := 0) rfl (signsOf_arcsObj n) (x := e)
    (y := Xc) hq).cast (tensorUnit_eq X).symm rfl
  simpa [rightUnitor_inv_eq] using h

/-- **The plug under a class, after a class and a row of clasps, presents their composite.** -/
theorem presentsHom_plug {R : LagrangianClass g (f + n)} {Xc : LagrangianClass n 0}
    {WR : List (Slab RibbonCat.sig)} {c : ↥(PureBraidGroup n)}
    (hR : PresentsWord (pairSigns (f + n)) (pairSigns g) WR R.1) (hX : IsSlotCap ↑c Xc)
    (hW : IsPath (pairSigns (f + n)) WR (pairSigns g))
    {E : ofList (pairSigns f) ⟶ ofList (pairSigns f)} {e : LagrangianClass f f}
    (hE : PresentsHom E e.1) :
    PresentsHom (E ≫ claspLine f ≫ plug (cup true) (cap' true) c (capBody WR hW))
      (LagrangianClass.comp R (LagrangianClass.tensor e Xc)).1 := by
  obtain ⟨q, hq, hc⟩ := exists_presentsMap_clasped hX
  have hM : signsOf (ofList (pairSigns f) ⊗ arcsObj (pt true) (pt false) n) =
      pairSigns (f + n) := by
    rw [pairSigns_add, arcsObj_eq_ofList]
    rfl
  have hbody : PresentsMap (capBody WR hW) R.1 := by
    have h := PresentsMap.cast (X := ofList (pairSigns (f + n))) (Y := ofList (pairSigns g))
      (φ := ofWord WR hW) ⟨_, hW, rfl, hR⟩
      ((congrArg (ofList (pairSigns f) ⊗ ·) (arcsObj_eq_ofList n)).trans
        (congrArg ofList (pairSigns_add f n).symm)) rfl
    rw [capBody, arcsIso_hom, whiskerLeft_eqToHom]
    erw [eqToHom_trans_assoc]
    simpa using h
  have h := PresentsMap.comp_clasp (X := ofList (pairSigns f)) (Y := ofList (pairSigns g)) rfl hM
    rfl (exists_claspSlabs_tensor rfl (signsOf_arcsObj n)
      ⟨isPath_claspSlabs f, ofWord_claspSlabs f _⟩ (ofWord_claspSlabs_arcs n)) hbody
    (PresentsMap.tensor_cap (X := ofList (pairSigns f)) (Y := ofList (pairSigns f)) rfl rfl hE hq)
  have key : E ≫ claspLine f ≫ plug (cup true) (cap' true) c (capBody WR hW) =
      ((ρ_ (ofList (pairSigns f))).inv ≫ (E ⊗ₘ q)) ≫
        (claspLine f ⊗ₘ claspMany (cup true) (cap' true) n) ≫ capBody WR hW := by
    rw [plug, hc, Category.assoc, tensorHom_comp_tensorHom_assoc,
      MonoidalCategory.tensorHom_def, Category.assoc, ← rightUnitor_inv_naturality_assoc]
    exact Category.assoc _ _ _ |>.symm
  rw [key]
  exact h

/-- `V` between pure braids of the legs of the ends and of the leaves, and caps on the leaves. -/
def productPlat (xB xT : ↥(PureBraidGroup (2 * g + 2 * n)))
    (V : ofList (pairSigns g) ⟶ ofList (pairSigns g))
    (caps : Fin n → (pt true ⊗ pt false ⟶ 𝟙_ RibbonCat)) :
    ofList (pairSigns g) ⊗ arcsObj (pt true) (pt false) n ⟶ ofList (pairSigns g) :=
  (arcsIso g).inv ▷ arcsObj (pt true) (pt false) n ≫ bandsMap xB ≫
    ((arcsIso g).hom ≫ V ≫ (arcsIso g).inv) ▷ arcsObj (pt true) (pt false) n ≫ bandsMap xT ≫
      arcsObj (pt true) (pt false) g ◁ capsList caps ≫ (ρ_ _).hom ≫ (arcsIso g).hom

/-- The labels of two rows of arcs. -/
theorem pairEnds_append {β : Type*} (as bs : List β) :
    pairEnds (as ++ bs) = pairEnds as ++ pairEnds bs := List.flatMap_append

/-- A pure braid of two rows of arcs is read. -/
theorem readsMap_bandsMap {β : Type*} [DecidableEq β] (x : ↥(PureBraidGroup (2 * g + 2 * n)))
    {as bs : List β} (ha : as.length = g) (hb : bs.length = n) :
    ReadsMap (bandsMap (s := pt true) (s' := pt false) x) (pairEnds (as ++ bs))
      (pairEnds (as ++ bs)) := by
  have hA : (pairEnds (as ++ bs)).map Prod.snd =
      signsOf (arcsObj (pt true) (pt false) g ⊗ arcsObj (pt true) (pt false) n) := by
    rw [map_snd_pairEnds, List.length_append, ha, hb, signsOf_arcsObj_tensor]
  have hL : legsList (pt true) (pt false) g ++ legsList (pt true) (pt false) n =
      ((pairEnds (as ++ bs)).map Prod.snd).map pt := by
    rw [map_snd_pairEnds, List.length_append, ha, hb, pairSigns_add, List.map_append,
      legsList_eq_map, legsList_eq_map]
  obtain ⟨eI, hI, hI'⟩ : ∃ e : arcsObj (pt true) (pt false) g ⊗ arcsObj (pt true) (pt false) n =
      prodList (legsList (pt true) (pt false) g ++ legsList (pt true) (pt false) n),
      (bandsIso (pt true) (pt false) g n).hom = eqToHom e ∧
        (bandsIso (pt true) (pt false) g n).inv = eqToHom e.symm := by
    refine ⟨((prodList_append _ _).symm.trans (congrArg₂ (· ⊗ ·) (prodList_legsList _ _ g)
      (prodList_legsList _ _ n))).symm, ?_, ?_⟩ <;>
    · simp [bandsIso, legsJoin, appendIso_hom, appendIso_inv, legsIso_hom, legsIso_inv,
        whiskerLeft_eqToHom]
  rw [bandsMap, hI, hI']
  exact (ReadsMap.eqToHom _ hA).comp ((readsMap_braidMap hL _ x).comp
    (ReadsMap.eqToHom _ (hA.trans (congrArg signsOf eI))))

/-- **Only the class of `V` matters**: plugs with two morphisms that present one class present
the same class. -/
theorem plug_product_congr {c : ↥(PureBraidGroup n)} {Xc : LagrangianClass n 0}
    (hX : IsSlotCap ↑c Xc) (xB xT : ↥(PureBraidGroup (2 * g + 2 * n)))
    {caps : Fin n → (pt true ⊗ pt false ⟶ 𝟙_ RibbonCat)}
    (hcaps : ∀ (i : Fin n) (a : ArcIndex g (g + n)), ReadsMap (caps i) [(a, true), (a, false)] [])
    {V V' : ofList (pairSigns g) ⟶ ofList (pairSigns g)} {x : LagrangianClass g g}
    (hV : PresentsHom V x.1) (hV' : PresentsHom V' x.1)
    {E : ofList (pairSigns g) ⟶ ofList (pairSigns g)} {e : LagrangianClass g g}
    (hE : PresentsHom E e.1) {y y' : CobordismClass g g}
    (hy : PresentsHom (E ≫ claspLine g ≫
      plug (cup true) (cap' true) c (productPlat xB xT V caps)) y)
    (hy' : PresentsHom (E ≫ claspLine g ≫
      plug (cup true) (cap' true) c (productPlat xB xT V' caps)) y') : y = y' := by
  obtain ⟨q, hq, hclasp⟩ := exists_presentsMap_clasped hX
  let A := arcsObj (pt true) (pt false) g
  let B := arcsObj (pt true) (pt false) n
  let G : A ⟶ A := tensorMany (bandGadget (cup true) (cap' true)) g
  let Gn : B ⟶ B := tensorMany (bandGadget (cup true) (cap' true)) n
  have eA := arcsObj_eq_ofList g
  have hA := signsOf_arcsObj g
  have hAB := signsOf_arcsObj_tensor g n
  -- the lowest piece
  have hE' : PresentsMap ((arcsIso g).hom ≫ E ≫ (arcsIso g).inv) e.1 := by
    rw [arcsIso_hom, arcsIso_inv]
    exact PresentsMap.cast (X := ofList (pairSigns g)) (Y := ofList (pairSigns g)) hE eA eA.symm
  have hlow := PresentsMap.tensor_cap hA hA hE' hq
  -- the braids with hooks
  obtain ⟨CB, hCB⟩ : ∃ z : CobordismClass (g + n) (g + n),
      PresentsMap (bandsMap xB ≫ (G ⊗ₘ Gn)) z := by
    let ts : List (ArcIndex (g + n) (g + n)) := (List.finRange (g + n)).map Sum.inl
    let bs : List (ArcIndex (g + n) (g + n)) := (List.finRange (g + n)).map Sum.inr
    have hr := (readsMap_bandsMap xB (as := bs.take g) (bs := bs.drop g) (by simp [bs])
      (by simp [bs])).comp (((pairEnds_append _ _).symm ▸
        (readsMap_gadgets (ts.take g) (bs.take g) (by simp [ts]) (by simp [bs])).tensorHom
          (readsMap_gadgets (ts.drop g) (bs.drop g) (by simp [ts]) (by simp [bs]))))
    rw [List.take_append_drop] at hr
    exact exists_presentsMap_of_reads hAB hAB hr (by
      rw [← pairEnds_append, List.take_append_drop])
  obtain ⟨CT, hCT⟩ : ∃ z : CobordismClass g (g + n),
      PresentsMap (G ▷ B ≫ bandsMap xT ≫ A ◁ capsList caps ≫ (ρ_ A).hom) z := by
    let ts : List (ArcIndex g (g + n)) := (List.finRange g).map Sum.inl
    let bs : List (ArcIndex g (g + n)) := (List.finRange (g + n)).map Sum.inr
    have hs : (pairEnds (bs.drop g)).map Prod.snd = signsOf B :=
      map_snd_pairEnds_eq (by simp [bs])
    have ht : (pairEnds ts).map Prod.snd = signsOf A := map_snd_pairEnds_eq (by simp [ts])
    have hr := ((readsMap_gadgets ts (bs.take g) (by simp [ts]) (by simp [bs])).whiskerRight hs).comp
      ((pairEnds_append _ _ ▸ readsMap_bandsMap xT (as := ts) (bs := bs.drop g) (by simp [ts])
        (by simp [bs])).comp
      ((((readsMap_capsList (κ := ArcIndex g (g + n)) hcaps (bs.drop g) (by simp [bs])).whiskerLeft
        ht)).comp (ψ := (ρ_ A).hom) (C := pairEnds ts) (by
          rw [rightUnitor_hom_eq, List.append_nil]
          exact ReadsMap.eqToHom _ (ht.trans (tensorUnit_eq A).symm))))
    rw [← pairEnds_append, List.take_append_drop] at hr
    exact exists_presentsMap_of_reads hAB hA hr rfl
  -- every such plug presents the composite
  let z := CobordismClass.comp (idClass g).1 (CobordismClass.comp CT
    (CobordismClass.comp (LagrangianClass.tensor x (idClass n)).1
      (CobordismClass.comp CB (LagrangianClass.tensor e Xc).1)))
  suffices key : ∀ {W : ofList (pairSigns g) ⟶ ofList (pairSigns g)}, PresentsHom W x.1 →
      ∀ {w : CobordismClass g g}, PresentsHom (E ≫ claspLine g ≫
        plug (cup true) (cap' true) c (productPlat xB xT W caps)) w → w = z from
    (key hV hy).trans (key hV' hy').symm
  intro W hW w hw
  obtain ⟨W', hW'e, hW'⟩ : ∃ W' : A ⟶ A, W' = (arcsIso g).hom ≫ W ≫ (arcsIso g).inv ∧
      PresentsMap W' x.1 := ⟨_, rfl, by
    rw [arcsIso_hom, arcsIso_inv]
    exact PresentsMap.cast (X := ofList (pairSigns g)) (Y := ofList (pairSigns g)) hW eA eA.symm⟩
  have hT := ofWord_claspSlabs_arcs g
  have hTT := exists_claspSlabs_tensor hA (signsOf_arcsObj n) hT (ofWord_claspSlabs_arcs n)
  have hG := presentsMap_gadgets g
  have hGW : PresentsMap (G ≫ claspMany (cup true) (cap' true) g ≫ W') x.1 := by
    have h := PresentsMap.comp_clasp hA hA hA hT hW' hG
    rwa [show CobordismClass.comp x.1 (idClass g).1 = x.1 from
      CobordismClass.comp_identity x.1] at h
  have hmid := hGW.tensor hA hA (signsOf_arcsObj n) (signsOf_arcsObj n) (presentsMap_gadgets n)
  have hR := PresentsMap.comp_clasp hA hA hA hT hG (PresentsMap.comp_clasp hA hAB hA hTT hCT
    (PresentsMap.comp_clasp hA hAB hAB hTT hmid (PresentsMap.comp_clasp hA hAB hAB hTT hCB hlow)))
  have hL : PresentsMap (((arcsIso g).hom ≫ (E ≫ claspLine g ≫
      plug (cup true) (cap' true) c (productPlat xB xT W caps)) ≫ (arcsIso g).inv) ≫
        claspMany (cup true) (cap' true) g ≫ G) (CobordismClass.comp (idClass g).1 w) := by
    refine PresentsMap.comp_clasp hA hA hA hT hG ?_
    rw [arcsIso_hom, arcsIso_inv]
    exact PresentsMap.cast (X := ofList (pairSigns g)) (Y := ofList (pairSigns g)) hw eA eA.symm
  rw [show CobordismClass.comp (idClass g).1 w = w from CobordismClass.identity_comp w] at hL
  have hs := ((slotEq_cut_product (cup true) (cap' true)
    (Ψ := fun φ : A ⟶ A => {a : CobordismClass g g | PresentsMap φ a})
    (fun σ P Q => presentsHom_linkedPair' (v := signsOf A) (u := signsOf A) σ P Q)
    xB xT q W' (capsList caps)).comp_left ((arcsIso g).hom ≫ E ≫ (arcsIso g).inv)) (𝟙_ RibbonCat)
      (𝟙_ RibbonCat) ((ρ_ A).inv ≫ (λ_ A).inv ▷ 𝟙_ RibbonCat)
      ((λ_ A).hom ▷ 𝟙_ RibbonCat ≫ (ρ_ A).hom)
  have hcl : ∀ φ : A ⟶ A, ((ρ_ A).inv ≫ (λ_ A).inv ▷ 𝟙_ RibbonCat) ≫
      (𝟙_ RibbonCat ◁ φ) ▷ 𝟙_ RibbonCat ≫ ((λ_ A).hom ▷ 𝟙_ RibbonCat ≫ (ρ_ A).hom) = φ :=
    fun φ => by monoidal
  rw [hcl, hcl] at hs
  have hleft : ((arcsIso g).hom ≫ (E ≫ claspLine g ≫
      plug (cup true) (cap' true) c (productPlat xB xT W caps)) ≫ (arcsIso g).inv) ≫
        claspMany (cup true) (cap' true) g ≫ G =
      ((arcsIso g).hom ≫ E ≫ (arcsIso g).inv) ≫ claspMany (cup true) (cap' true) g ≫
        ((ρ_ A).inv ≫ A ◁ (q ≫ claspMany (cup true) (cap' true) n) ≫ bandsMap xB ≫ W' ▷ B ≫
          bandsMap xT ≫ A ◁ capsList caps ≫ (ρ_ A).hom) ≫
        claspMany (cup true) (cap' true) g ≫ G := by
    simp only [plug, hclasp, productPlat, claspMany_eq_claspLine g, hW'e, Category.assoc,
      Iso.inv_hom_id_assoc]
    have move : ∀ {Z A' B' T' : RibbonCat} (f : Z ⟶ A') (r : 𝟙_ RibbonCat ⟶ B')
        (h : A' ⊗ B' ⟶ T'), f ≫ (ρ_ A').inv ≫ A' ◁ r ≫ h =
          (ρ_ Z).inv ≫ Z ◁ r ≫ f ▷ B' ≫ h := fun f r h => by
      rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
    erw [move, move, move, move, move, move, move]
    rfl
  rw [hleft] at hL
  refine PresentsMap.unique ((Set.ext_iff.1 hs w).1 hL) ?_
  have hk : ((arcsIso g).hom ≫ E ≫ (arcsIso g).inv) ≫ (ρ_ A).inv ≫ A ◁ q =
      (ρ_ A).inv ≫ (((arcsIso g).hom ≫ E ≫ (arcsIso g).inv) ⊗ₘ q) := by
    rw [MonoidalCategory.tensorHom_def, rightUnitor_inv_naturality_assoc]
  rw [← Category.assoc]
  erw [hk]
  simp only [Category.assoc] at hR ⊢
  exact hR

end FiniteTypeFoundations

end

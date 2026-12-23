/-
Classes with caps whose plugs are plats over one product part.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.Product
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.SplitPlat
import Canon.FiniteTypeFoundations.FiniteType.Proofs.BorromeanWindows.WordFields

/-!
# A common product part

Two classes with slot caps are `Y_k`-equivalent when their plugs are replaceable, up to this
equivalence in every slot, by plugs of one braid with the same leaves about product parts which,
with hooks clasped below them, present one class.

## Main results

* `FiniteTypeFoundations.ykEquivalent_withCap_of_product`.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat Braid
open Autonomous.WordCat (Slab IsPath)
open FiniteTypeFoundations.LinkedRings

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
variable {s s' : C} (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C)
variable {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α}
variable (hpair : ∀ σ B E, SlotEq Ψ (linkedPair η ev σ B E) (clasp σ B E))

include hpair in
/-- Under clasped rows a braid absorbs a row of hooks and clasps of the first arcs. -/
theorem slotEq_bandsMap_hooks {g n : ℕ} (x : ↥(PureBraidGroup (2 * g + 2 * n))) :
    SlotEq Ψ ((claspMany η ev g ⊗ₘ claspMany η ev n) ≫ bandsMap x ≫
        (tensorMany (bandGadget η ev) g ≫ claspMany η ev g) ▷ arcsObj s s' n)
      ((claspMany η ev g ⊗ₘ claspMany η ev n) ≫ bandsMap x) := by
  have hc : ∀ m, SlotEq Ψ (tensorMany (claspArcs η ev ≫ bandGadget η ev) m)
      (tensorMany (bandGadget η ev) m ≫ claspMany η ev m) := fun m => by
    rw [claspMany_eq_tensorMany, tensorMany_comp]
    exact (gadget_claspArcs η ev hpair).symm.tensorMany m
  have ht : SlotEq Ψ ((tensorMany (bandGadget η ev) g ≫ claspMany η ev g) ≫
      tensorMany (bandGadget η ev) g ≫ claspMany η ev g)
      (tensorMany (bandGadget η ev) g ≫ claspMany η ev g) := by
    have h := (claspArcs_gadget_claspArcs η ev hpair).tensorMany g
    simp only [← tensorMany_comp, ← claspMany_eq_tensorMany] at h
    rw [Category.assoc]
    exact h.comp_left _
  have h₁ := ((((hc g).tensorHom (hc n)).comp_left (bandsMap x)).comp_left
    (claspMany η ev g ⊗ₘ claspMany η ev n)).symm.trans (slotEq_bandsMap_above η ev hpair x)
  refine (SlotEq.of_eq (Category.assoc _ _ _).symm).trans ((h₁.symm.comp_right _).trans
    (.trans (.of_eq ?_) ((((ht.tensorHom (.of_eq rfl)).comp_left (bandsMap x)).comp_left
      (claspMany η ev g ⊗ₘ claspMany η ev n)).trans h₁)))
  simp only [Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]

end FiniteTypeFoundations.LinkedRings

namespace FiniteTypeFoundations

variable {g m m' n k : ℕ}

/-- Morphisms equal in every slot are equally replaced. -/
theorem slotEq_apply {v u : List Bool} {α : Type*} {Ψ : (ofList v ⟶ ofList u) → α}
    {φ ψ : ofList v ⟶ ofList u} (h : SlotEq Ψ φ ψ) : Ψ φ = Ψ ψ := by
  have key : ∀ χ : ofList v ⟶ ofList u,
      ((λ_ _).inv ≫ (ρ_ _).inv) ≫ (𝟙_ RibbonCat ◁ χ) ▷ 𝟙_ RibbonCat ≫
        ((ρ_ _).hom ≫ (λ_ _).hom) = χ := fun χ => by monoidal
  have := h (𝟙_ RibbonCat) (𝟙_ RibbonCat) ((λ_ (ofList v)).inv ≫ (ρ_ _).inv)
    ((ρ_ _).hom ≫ (λ_ (ofList u)).hom)
  rwa [key, key] at this

/-- A row of hooks of the ends, clasped, before a morphism of them. -/
abbrev hookedPart (V : ofList (pairSigns g) ⟶ ofList (pairSigns g)) :
    ofList (pairSigns g) ⟶ ofList (pairSigns g) :=
  (arcsIso g).inv ≫ (tensorMany (bandGadget (cup true) (cap' true)) g ≫
    claspMany (cup true) (cap' true) g) ≫ (arcsIso g).hom ≫ V

/-- Under a clasped row the product part may be hooked. -/
theorem slotEq_hookedPart {c : ↥(PureBraidGroup n)} {Xc : LagrangianClass n 0}
    (hX : IsSlotCap ↑c Xc) (xB xT : ↥(PureBraidGroup (2 * g + 2 * n)))
    (V : ofList (pairSigns g) ⟶ ofList (pairSigns g))
    (caps : Fin n → (pt true ⊗ pt false ⟶ 𝟙_ RibbonCat)) :
    SlotEq (presentedUpTo g g k (v := pairSigns g) (u := pairSigns g))
      (claspLine g ≫ plug (cup true) (cap' true) c (productPlat xB xT (hookedPart V) caps))
      (claspLine g ≫ plug (cup true) (cap' true) c (productPlat xB xT V caps)) := by
  obtain ⟨q, -, hclasp⟩ := exists_presentsMap_clasped hX
  obtain ⟨G, hG⟩ : ∃ G : arcsObj (pt true) (pt false) g ⟶ arcsObj (pt true) (pt false) g,
      G = tensorMany (bandGadget (cup true) (cap' true)) g := ⟨_, rfl⟩
  have h := ((((slotEq_bandsMap_hooks (cup true) (cap' true)
    (fun σ B F => slotEq_presentedUpTo_of_presentsHom (g := g) (f := g) (v := pairSigns g)
      (u := pairSigns g) k (presentsHom_linkedPair' σ B F)) xB).comp_left
      ((arcsIso g).inv ≫ (ρ_ _).inv ≫ arcsObj (pt true) (pt false) g ◁ q))).comp_right
      (((arcsIso g).hom ≫ V ≫ (arcsIso g).inv) ▷ arcsObj (pt true) (pt false) n ≫ bandsMap xT ≫
        arcsObj (pt true) (pt false) g ◁ capsList caps ≫ (ρ_ _).hom ≫ (arcsIso g).hom))
  have e : ∀ W : arcsObj (pt true) (pt false) g ⟶ arcsObj (pt true) (pt false) g,
      claspLine g ≫ plug (cup true) (cap' true) c
        (productPlat xB xT ((arcsIso g).inv ≫ W ≫ (arcsIso g).hom) caps) =
      ((arcsIso g).inv ≫ (ρ_ _).inv ≫ arcsObj (pt true) (pt false) g ◁ q) ≫
        (claspMany (cup true) (cap' true) g ⊗ₘ claspMany (cup true) (cap' true) n) ≫ bandsMap xB ≫
        W ▷ arcsObj (pt true) (pt false) n ≫ bandsMap xT ≫
        arcsObj (pt true) (pt false) g ◁ capsList caps ≫ (ρ_ _).hom ≫ (arcsIso g).hom := by
    intro W
    simp only [plug, hclasp, productPlat, Category.assoc, Iso.hom_inv_id_assoc,
      Iso.hom_inv_id, Category.comp_id]
    have move : ∀ {Z A B T : RibbonCat} (d : Z ⟶ A) (q : 𝟙_ RibbonCat ⟶ B) (r : B ⟶ B)
        (f : A ⊗ B ⟶ T), (ρ_ Z).inv ≫ Z ◁ (q ≫ r) ≫ d ▷ B ≫ f =
          d ≫ (ρ_ A).inv ≫ A ◁ q ≫ A ◁ r ≫ f := by
      intro Z A B T d q r f
      rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
        MonoidalCategory.whiskerLeft_comp_assoc, whisker_exchange_assoc]
    have move' : ∀ {A B T : RibbonCat} (d : A ⟶ A) (q : 𝟙_ RibbonCat ⟶ B) (r : B ⟶ B)
        (f : A ⊗ B ⟶ T), d ≫ (ρ_ A).inv ≫ A ◁ q ≫ A ◁ r ≫ f =
          (ρ_ A).inv ≫ A ◁ q ≫ (d ⊗ₘ r) ≫ f := by
      intro A B T d q r f
      rw [MonoidalCategory.tensorHom_def, rightUnitor_inv_naturality_assoc,
        ← whisker_exchange_assoc, Category.assoc]
    erw [move]
    rw [← Category.assoc (claspLine g), show claspLine g ≫ (arcsIso g).inv =
      (arcsIso g).inv ≫ claspMany (cup true) (cap' true) g by
        rw [claspMany_eq_claspLine, Iso.inv_hom_id_assoc], Category.assoc]
    erw [move']
  have e₁ := e ((tensorMany (bandGadget (cup true) (cap' true)) g ≫
    claspMany (cup true) (cap' true) g) ≫ (arcsIso g).hom ≫ V ≫ (arcsIso g).inv)
  have e₂ := e ((arcsIso g).hom ≫ V ≫ (arcsIso g).inv)
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Iso.inv_hom_id_assoc] at e₁ e₂
  simp only [hookedPart, Category.assoc]
  refine (SlotEq.of_eq e₁).trans ((SlotEq.trans (.of_eq ?_) h).trans (.of_eq (e₂.trans ?_).symm))
  · simp only [Category.assoc, MonoidalCategory.comp_whiskerRight]
    rfl
  · simp only [Category.assoc]

/-- **Only the class of the common product part matters.** -/
theorem ykEquivalent_withCap_of_product {R : LagrangianClass g (g + m)}
    {R' : LagrangianClass g (g + m')} {X : LagrangianClass m 0} {X' : LagrangianClass m' 0}
    {WR WR' : List (Slab RibbonCat.sig)} {c : ↥(PureBraidGroup m)} {c' : ↥(PureBraidGroup m')}
    (hR : PresentsWord (pairSigns (g + m)) (pairSigns g) WR R.1)
    (hR' : PresentsWord (pairSigns (g + m')) (pairSigns g) WR' R'.1)
    (hX : IsSlotCap ↑c X) (hX' : IsSlotCap ↑c' X') {u : ↥(PureBraidGroup n)}
    {Xu : LagrangianClass n 0} (hu : IsSlotCap ↑u Xu)
    {xB xT : ↥(PureBraidGroup (2 * g + 2 * n))}
    {caps : Fin n → (pt true ⊗ pt false ⟶ 𝟙_ RibbonCat)}
    (hcaps : ∀ (i : Fin n) (a : ArcIndex g (g + n)), ReadsMap (caps i) [(a, true), (a, false)] [])
    {V V' : ofList (pairSigns g) ⟶ ofList (pairSigns g)} {x : LagrangianClass g g}
    (hV : PresentsHom (hookedPart V) x.1) (hV' : PresentsHom (hookedPart V') x.1)
    (h : SlotEq (presentedUpTo g g k (v := pairSigns g) (u := pairSigns g))
      (plug (cup true) (cap' true) c (capBody WR hR.isPath))
      (plug (cup true) (cap' true) u (productPlat xB xT V caps)))
    (h' : SlotEq (presentedUpTo g g k (v := pairSigns g) (u := pairSigns g))
      (plug (cup true) (cap' true) c' (capBody WR' hR'.isPath))
      (plug (cup true) (cap' true) u (productPlat xB xT V' caps))) :
    YkEquivalent k (withCap R X).1 (withCap R' X').1 := by
  obtain ⟨WI, hI⟩ := exists_presentsWord (idClass g)
  let E : ofList (pairSigns g) ⟶ ofList (pairSigns g) := ofWord WI hI.isPath
  have hE : PresentsHom E (idClass g).1 := ⟨WI, hI.isPath, rfl, hI⟩
  obtain ⟨b, hb, hbk⟩ : (withCap R X).1 ∈ presentedUpTo g g k
      (E ≫ claspLine g ≫ plug (cup true) (cap' true) u (productPlat xB xT (hookedPart V) caps)) := by
    rw [← slotEq_apply (((h.comp_left (claspLine g)).trans
      (slotEq_hookedPart hu xB xT V caps).symm).comp_left E)]
    exact ⟨_, presentsHom_plug hR hX hR.isPath hE, Relation.EqvGen.refl _⟩
  obtain ⟨b', hb', hbk'⟩ : (withCap R' X').1 ∈ presentedUpTo g g k
      (E ≫ claspLine g ≫
      plug (cup true) (cap' true) u (productPlat xB xT (hookedPart V') caps)) := by
    rw [← slotEq_apply (((h'.comp_left (claspLine g)).trans
      (slotEq_hookedPart hu xB xT V' caps).symm).comp_left E)]
    exact ⟨_, presentsHom_plug hR' hX' hR'.isPath hE, Relation.EqvGen.refl _⟩
  obtain rfl := plug_product_congr hu xB xT hcaps hV hV' hE hb hb'
  exact Relation.EqvGen.trans _ _ _ hbk (Relation.EqvGen.symm _ _ hbk')

end FiniteTypeFoundations

end

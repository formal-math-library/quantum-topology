/-
The top part of a tangle presenting the identity.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Dig.ClaspCup
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Dig.TopJuxtaposition
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.HookIdentity
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.SlotCapTensor
import Canon.FiniteTypeFoundations.FiniteType.Proofs.BorromeanWindows.WordFields
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.IdentityTensor
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LinkedRings.CupClasps

/-!
# The top part of the identity

For one pair, the clasp in the cube presents a class `x` which has a left inverse and whose top
part presents the slot cap `X` of the unit braid; `x ∘ X = X` in the calculus of words, so the top
part of a tangle presenting the identity presents `X`.  Juxtaposing gives the same for any number
of pairs.

## Main results

* `FiniteTypeFoundations.presentsClass_topPart_idClass`.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat Braid
open Autonomous.WordCat (Slab IsPath)
open FiniteTypeFoundations.LinkedRings (SlotEq claspArcs)

noncomputable section

namespace FiniteTypeFoundations

open BottomTopTangle

variable {n : ℕ}

/-- The word of cups presents the slot cap of the unit braid of one pair. -/
theorem IsSlotCap.presentsWord_one {X : LagrangianClass 1 0} (hX : IsSlotCap 1 X) :
    PresentsWord (pairSigns 0) (pairSigns 1) (cupSlabs 1) X.1 := by
  obtain ⟨v, -, hX⟩ := hX
  obtain rfl : v = [] := List.eq_nil_iff_forall_not_mem.2 fun x _ => x.1.elim0
  rw [IsPlatClass, platSlabs_zero] at hX
  exact hX.congr (isPath_cupSlabs 1) fun _ => RibbonCat.ofWord_congr rfl _ _

/-- A clasp on the slot cap of the unit braid, twice, is that cap. -/
theorem comp_clasp_cup {x : CobordismClass 1 1} {X : LagrangianClass 1 0} (hX : IsSlotCap 1 X)
    (hx : PresentsWord (pairSigns 1) (pairSigns 1) (claspSlabs 1) x) :
    CobordismClass.comp x X.1 = X.1 := by
  have hX₁ := hX.presentsWord_one
  have hcomp := hx.comp_class hX₁
  have hp : IsPath (pairSigns 1) (claspSlabs 1) (pairSigns 1) := isPath_claspSlabs 1
  have hc : IsPath ([] : List Bool) (cupSlabs 1) [true, false] := isPath_cupSlabs 1
  have hT : ofWord (claspSlabs 1) isPath_claspSlabs_one =
      claspArcs (RibbonCat.cup true) (cap' true) := ofWord_claspSlabs_one
  have hm : PresentsHom (g := 1) (f := 0) (v := []) (u := [true, false])
      (RibbonCat.cup true ≫ claspArcs (RibbonCat.cup true) (cap' true) ≫
        claspArcs (RibbonCat.cup true) (cap' true)) (CobordismClass.comp x X.1) :=
    ⟨_, (hc.append isPath_claspSlabs_one).append isPath_claspSlabs_one, by
      refine (ofWord_append (hc.append isPath_claspSlabs_one) isPath_claspSlabs_one).trans ?_
      refine ((congrArg (· ≫ _) (ofWord_append hc isPath_claspSlabs_one)).trans
        (Category.assoc _ _ _)).trans ?_
      rw [hT]
      rfl, hcomp⟩
  have hs := LinkedRings.cup_claspArcs_claspArcs_slotEq
    (Ψ := fun φ : ofList ([] : List Bool) ⟶ ofList [true, false] =>
      {c : CobordismClass 1 0 | PresentsHom φ c})
    (RibbonCat.cup true) (cap' true) presentsHom_linkedPair'
    (𝟙_ RibbonCat) (𝟙_ RibbonCat) ((ρ_ _).inv ≫ (λ_ _).inv ▷ 𝟙_ RibbonCat)
    ((λ_ _).hom ▷ 𝟙_ RibbonCat ≫ (ρ_ _).hom)
  have hcl : ∀ φ : 𝟙_ RibbonCat ⟶ pt true ⊗ pt (!true),
      ((ρ_ _).inv ≫ (λ_ _).inv ▷ 𝟙_ RibbonCat) ≫ (𝟙_ RibbonCat ◁ φ) ▷ 𝟙_ RibbonCat ≫
        ((λ_ _).hom ▷ 𝟙_ RibbonCat ≫ (ρ_ _).hom) = φ := fun φ => by monoidal
  erw [hcl, hcl] at hs
  obtain ⟨W, hW, e, hW'⟩ := (Set.ext_iff.1 hs _).1 hm
  exact hW'.eq_of_ofWord_eq hX₁ fun _ _ => e.trans rfl

/-- The class of the clasp has a left inverse. -/
theorem exists_leftInverse_clasp :
    ∃ (M : Cobordism 1 1) (y : CobordismClass 1 1), (claspBottomTop 1).Presents M ∧
      CobordismClass.comp y (CobordismClass.mk M) = (idClass 1).1 := by
  obtain ⟨H, hH, hpres, hdig⟩ := exists_claspInputs (exists_claspProduct 1)
  obtain ⟨C, j, hj⟩ := (claspBottomTop 1).exists_isEvidentDig
  obtain ⟨Φ, hΦt, hΦb, hΦs⟩ := hdig C j hj
  have hH' : ∀ z : standardSurface 1, max |(z : Space) 0| |(z : Space) 1| = 1 → H.symm z = z :=
    fun z hz => H.symm_apply_eq.2 (hH z hz).symm
  -- composing under a reparametrised product is reparametrising
  have hcomp : ∀ (G : standardSurface 1 ≃ₜ standardSurface 1)
      (hG : ∀ z : standardSurface 1, max |(z : Space) 0| |(z : Space) 1| = 1 → G z = z)
      (N : Cobordism 1 1),
      CobordismClass.comp (CobordismClass.mk ((Cobordism.identity 1).reparametrise G hG))
          (CobordismClass.mk N) =
        CobordismClass.mk (N.reparametrise G hG) := fun G hG N => by
    obtain ⟨P, hP⟩ := Cobordism.exists_isComposite (Cobordism.identity 1) N
    rw [CobordismClass.comp_mk (hP.reparametrise hG)]
    obtain ⟨F, hF, -⟩ := hP.equivalent_of_identity_left
    exact Quot.sound (Cobordism.equivalent_of_homeomorph F fun p => hF _)
  have hinv : CobordismClass.comp
      (CobordismClass.mk ((Cobordism.identity 1).reparametrise H.symm hH'))
      (CobordismClass.mk ((Cobordism.identity 1).reparametrise H hH)) =
        CobordismClass.mk (Cobordism.identity 1) := by
    rw [hcomp]
    refine Quot.sound (Cobordism.equivalent_of_homeomorph (Homeomorph.refl _) fun p => ?_)
    exact congrArg (Cobordism.identity 1).param
      ((TopReparametrisation.homeomorph H hH).apply_symm_apply p)
  have hC : CobordismClass.mk C =
      CobordismClass.mk ((Cobordism.identity 1).reparametrise H hH) := by
    obtain ⟨U, hU⟩ := Cobordism.exists_isComposite C (Cobordism.identity 1)
    rw [← CobordismClass.comp_identity (CobordismClass.mk C), CobordismClass.comp_mk hU]
    exact Quot.sound ((hU.identity_of_product hH Φ hΦt hΦb hΦs).equivalent_of_identity_left)
  set q' := CobordismClass.mk ((Cobordism.identity 1).reparametrise H.symm hH')
  refine ⟨C.reparametrise H hH, CobordismClass.comp q' q', hpres 1 _ C j hj, ?_⟩
  rw [← hcomp H hH C, hC, CobordismClass.comp_assoc, ← CobordismClass.comp_assoc q'
    (CobordismClass.mk ((Cobordism.identity 1).reparametrise H hH)), hinv,
    CobordismClass.identity_comp, hinv]
  rfl

/-- The case of one pair. -/
theorem presentsClass_topPart_idClass_one {X : LagrangianClass 1 0} (hX : IsSlotCap 1 X)
    {T : BottomTopTangle 1 1} (hT : T.PresentsClass (idClass 1).1) :
    T.topPart.PresentsClass X.1 := by
  obtain ⟨k, hk⟩ := T.topPart.exists_presentsClass
  obtain ⟨M, y, hM, hy⟩ := exists_leftInverse_clasp
  have hB : (claspBottomTop 1).PresentsClass
      (CobordismClass.comp (CobordismClass.mk M) (idClass 1).1) :=
    ⟨M, hM, (CobordismClass.comp_identity _).symm⟩
  have h : CobordismClass.comp (CobordismClass.mk M) k = X.1 :=
    (hB.topPart_comp hT hk).unique (presentsClass_claspBottomTop_topPart hX)
  have e : ∀ c, CobordismClass.comp (CobordismClass.mk M) c = X.1 →
      c = CobordismClass.comp y X.1 :=
    fun c hc => by
      rw [← hc, ← CobordismClass.comp_assoc, hy]
      exact (CobordismClass.identity_comp c).symm
  rwa [e k h, ← e X.1 (comp_clasp_cup hX (presentsWord_claspBottomTop hM))] at hk

/-- **The top part of a tangle presenting the identity presents the slot cap of the unit
braid.** -/
theorem presentsClass_topPart_idClass :
    ∀ {n : ℕ} {X : LagrangianClass n 0}, IsSlotCap 1 X →
      ∀ {T : BottomTopTangle n n}, T.PresentsClass (idClass n).1 → T.topPart.PresentsClass X.1
  | 0, X, hX, T, hT => by
    have hid : IsSlotCap 1 (idClass 0) := ⟨[], rfl, presentsWord_nil⟩
    rw [hX.unique (c := (1 : ↥(PureBraidGroup 0))) hid]
    have e : T.topPart = T := by
      obtain ⟨C, t, h1, h2, h3, h4⟩ := T
      obtain rfl : t = fun a => isEmptyElim a := funext fun a => isEmptyElim a
      rfl
    rwa [e]
  | n + 1, X, hX, T, hT => by
    obtain ⟨Xn, hXn⟩ := exists_isSlotCap (1 : ↥(PureBraidGroup n)) (one_mem _)
    obtain ⟨X₁, hX₁⟩ := exists_isSlotCap (1 : ↥(PureBraidGroup 1)) (one_mem _)
    have hb : besideBraid (1 : ↥(PureBraidGroup n)) (1 : ↥(PureBraidGroup 1)) = 1 :=
      Subtype.ext (by simp [besideBraid])
    have hXe : X = LagrangianClass.tensor Xn X₁ := by
      refine hX.unique (c := (1 : ↥(PureBraidGroup (n + 1)))) ?_
      rw [← hb]
      exact IsSlotCap.tensor hXn hX₁
    subst hXe
    obtain ⟨Tn, hTn⟩ := (Cobordism.identity n).exists_presents
    obtain ⟨T₁, hT₁⟩ := (Cobordism.identity 1).exists_presents
    obtain ⟨R, ι, κ, H, hR⟩ :=
      exists_presents_tensor hTn hT₁ (Cobordism.isTensor_identity n 1)
    obtain ⟨k, hk⟩ := T.topPart.exists_presentsClass
    have hRT : R.PresentsClass (CobordismClass.comp (idClass (n + 1)).1 (idClass (n + 1)).1) :=
      ⟨_, hR, (CobordismClass.comp_identity _).symm⟩
    have h1 := hRT.topPart_comp hT hk
    have h2 := H.presentsClass_topPart
      (presentsClass_topPart_idClass hXn ⟨_, hTn, rfl⟩)
      (presentsClass_topPart_idClass_one hX₁ ⟨_, hT₁, rfl⟩)
    have e := h1.unique h2
    rw [show CobordismClass.comp (idClass (n + 1)).1 k = k from CobordismClass.identity_comp k] at e
    rwa [e] at hk

end FiniteTypeFoundations

end

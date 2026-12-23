/-
A hook presents the identity of the torus with one hole.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.ClaspLine
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.WordClass
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.PresentedSlots
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.ClaspProduct
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Forms
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Stacking.ClaspRow

/-!
# The identity as a hook

The class `u` of a bottom arc hooked by the left leg of a top arc absorbs the class `x` of a clasp,
`u ∘ x = x`: in the word of the composite two linked rings are a clasp.  The exterior of a clasp is
a product, so `x` has a right inverse and `u` is the identity.

## Main results

* `FiniteTypeFoundations.presentsWord_claspBottomTop`: the word of the class of a clasp.
* `FiniteTypeFoundations.exists_rightInverse_clasp`: the class of a clasp has a right inverse.
* `FiniteTypeFoundations.presentsWord_hook`: the hook presents the identity.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat
open Autonomous.WordCat (Slab IsPath)
open FiniteTypeFoundations.LinkedRings (SlotEq clasp claspArcs hookBand IsEventFamily eventForm)

noncomputable section

namespace FiniteTypeFoundations

open CompositeKernel (claspArc)

/-- The slabs of a clasp present what the clasp in the cube presents. -/
theorem presentsWord_claspBottomTop {M : Cobordism 1 1} (hM₀ : (claspBottomTop 1).Presents M) :
    PresentsWord (pairSigns 1) (pairSigns 1) (claspSlabs 1) (CobordismClass.mk M) := by
  obtain ⟨S, hS, hc⟩ := exists_isClaspTangle 1
  let D : QTangleDecomposition (ArcIndex 1 1 ⊕ Fin 0) :=
    (QTangleDecomposition.tangleT.renamed
      ((Equiv.prodUnique (Fin 2) (Fin 1)).symm.trans (claspArc 1))).renamed
      (Equiv.sumEmpty (ArcIndex 1 1) (Fin 0)).symm
  have hD : D.Presents (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin 0))) S := by
    refine (congrArg (fun e => D.Presents e S) (Equiv.ext fun x => ?_)).mp
      ((presents_tangleT hc).renamed (Equiv.sumEmpty (ArcIndex 1 1) (Fin 0)).symm)
    rcases x with x | x
    exacts [rfl, x.elim0]
  have h := PresentsWord.of_diagram hc.hasStandardEnds hD
    ⟨_, _, isSurgeryPresentation_claspBottomTop hS, hM₀, rfl⟩
  have e : D.slabWord = claspSlabs 1 := by
    show QTangleDecomposition.tangleT.slabWord = _
    simp [claspSlabs, pairSigns, Slab.addLeft, Slab.addRight]
  exact e ▸ h

/-- The clasp presents a class with a right inverse for the composition of classes. -/
theorem exists_rightInverse_clasp :
    ∃ (x : LagrangianClass 1 1) (y : CobordismClass 1 1),
      PresentsWord (pairSigns 1) (pairSigns 1) (claspSlabs 1) x.1 ∧
        CobordismClass.comp x.1 y = (idClass 1).1 := by
  obtain ⟨H, hH, hpres, hdig⟩ := exists_claspInputs (exists_claspProduct 1)
  obtain ⟨C, j, hj⟩ := (claspBottomTop 1).exists_isEvidentDig
  obtain ⟨Φ, hΦt, hΦb, hΦs⟩ := hdig C j hj
  have hM := presentsWord_claspBottomTop (hpres 1 _ C j hj)
  obtain ⟨x, hx, -⟩ := exists_presentsWord_of_readWord (n := 1) (m := 1) (claspSlabs 1)
    (isPath_claspSlabs 1) (new := [Sum.inl 0])
    (acc := [(-1, Sum.inr 0, Sum.inl 0), (-1, Sum.inl 0, Sum.inr 0)]) (A := fun _ _ => -1)
    (B := 0) rfl (List.Perm.refl _) (by decide)
  have hxM : x.1 = CobordismClass.mk (C.reparametrise H hH) := hx.unique hM
  -- the inverse
  have hH' : ∀ z : standardSurface 1, max |(z : Space) 0| |(z : Space) 1| = 1 → H.symm z = z :=
    fun z hz => H.symm_apply_eq.2 (hH z hz).symm
  set Q := (Cobordism.identity 1).reparametrise H.symm hH'
  have congrH : ∀ {M N : Cobordism 1 1}, M.Equivalent N →
      (M.reparametrise H hH).Equivalent (N.reparametrise H hH) := fun {M N} ⟨F, hF, _⟩ =>
    Cobordism.equivalent_of_homeomorph F fun p => hF _
  have hQ : (Q.reparametrise H hH).Equivalent (Cobordism.identity 1) :=
    Cobordism.equivalent_of_homeomorph (Homeomorph.refl _) fun p =>
      congrArg (Cobordism.identity 1).param
        ((TopReparametrisation.homeomorph H hH).symm_apply_apply p)
  obtain ⟨U, hU⟩ := Cobordism.exists_isComposite C Q
  have hU₁ : U.Equivalent (Cobordism.identity 1) :=
    (hU.identity_of_product hH Φ hΦt hΦb hΦs).equivalent_of_identity_left.trans hQ
  obtain ⟨P, hP⟩ := Cobordism.exists_isComposite (Cobordism.identity 1) Q
  refine ⟨x, CobordismClass.comp (CobordismClass.mk Q) (CobordismClass.mk Q), hx, ?_⟩
  rw [hxM, ← CobordismClass.comp_assoc, CobordismClass.comp_mk (hU.reparametrise hH),
    show CobordismClass.mk (U.reparametrise H hH) =
      CobordismClass.mk ((Cobordism.identity 1).reparametrise H hH) from Quot.sound (congrH hU₁),
    CobordismClass.comp_mk (hP.reparametrise hH)]
  exact Quot.sound ((congrH hP.equivalent_of_identity_left).trans hQ)

/-- The slabs of a hook. -/
abbrev hookPlat : List (Slab RibbonCat.sig) :=
  platSlabs 1 1 (fun _ => 0) (claspAt 1 2)

/-- The slabs of a hook go from a pair to a pair. -/
theorem isPath_hookPlat : IsPath [true, false] hookPlat [true, false] := by
  repeat' first | rfl | constructor

section Generic

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] {s s' : C}
  (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C)

/-- An arc whose left leg hooks one from below. -/
def hookPlatArcs : s ⊗ s' ⟶ s ⊗ s' :=
  (ρ_ _).inv ≫ (s ⊗ s') ◁ η ⊗≫ hookBand ev s ▷ s'

/-- The upper clasp and the hook, with the cups first. -/
theorem claspArcs_comp_hookPlatArcs :
    claspArcs η ev ≫ claspArcs η ev ≫ hookPlatArcs η ev =
      ((ρ_ (s ⊗ s')).inv ≫ (s ⊗ s') ◁ η ≫ (α_ (s ⊗ s') s s').inv) ≫
        ((s ⊗ s') ◁ ((λ_ s).inv ≫ η ▷ s) ⊗≫
          eventForm (λ_ (s ⊗ s')).inv ev s ▷ (s' ⊗ s) ⊗≫
            𝟙_ C ◁ (claspArcs η ev ▷ s ≫ hookBand ev s)) ▷ s' ≫ (λ_ s).hom ▷ s' := by
  calc claspArcs η ev ≫ claspArcs η ev ≫ hookPlatArcs η ev
    _ = 𝟙 (s ⊗ s') ⊗≫ (s ⊗ s') ◁ η ⊗≫ (s ◁ Pivotal.monodromy s' s) ▷ s' ⊗≫
        ev ▷ (s ⊗ s') ⊗≫ (claspArcs η ev ▷ 𝟙_ C ≫ (s ⊗ s') ◁ η) ⊗≫ hookBand ev s ▷ s' := by
        simp only [claspArcs, hookPlatArcs]; monoidal
    _ = 𝟙 (s ⊗ s') ⊗≫ (s ⊗ s') ◁ η ⊗≫ (s ◁ Pivotal.monodromy s' s) ▷ s' ⊗≫
        (ev ▷ ((s ⊗ s') ⊗ 𝟙_ C) ≫ 𝟙_ C ◁ ((s ⊗ s') ◁ η)) ⊗≫
          (claspArcs η ev ▷ s ≫ hookBand ev s) ▷ s' := by
        rw [← whisker_exchange (claspArcs η ev)]; monoidal
    _ = 𝟙 (s ⊗ s') ⊗≫ (s ⊗ s') ◁ η ⊗≫
        ((s ◁ Pivotal.monodromy s' s ▷ s') ▷ 𝟙_ C ≫ (s ⊗ (s' ⊗ s) ⊗ s') ◁ η) ⊗≫
          ev ▷ ((s ⊗ s') ⊗ (s ⊗ s')) ⊗≫ (claspArcs η ev ▷ s ≫ hookBand ev s) ▷ s' := by
        rw [← whisker_exchange ev]; monoidal
    _ = 𝟙 (s ⊗ s') ⊗≫ (s ⊗ s') ◁ (η ▷ 𝟙_ C ≫ (s ⊗ s') ◁ η) ⊗≫
        (s ◁ Pivotal.monodromy s' s ▷ s') ▷ (s ⊗ s') ⊗≫ ev ▷ ((s ⊗ s') ⊗ (s ⊗ s')) ⊗≫
          (claspArcs η ev ▷ s ≫ hookBand ev s) ▷ s' := by
        rw [← whisker_exchange (s ◁ Pivotal.monodromy s' s ▷ s')]; monoidal
    _ = _ := by
        rw [← whisker_exchange η]; simp only [eventForm]; monoidal

end Generic

/-- The morphism of a hook. -/
theorem ofWord_hookPlat :
    ofWord hookPlat isPath_hookPlat = hookPlatArcs (RibbonCat.cup true) (cap' true) := by
  simp only [hookPlatArcs, hookBand, clasp, braiding_pt_pt]
  rfl

/-- A clasp, a clasp and a hook are a clasp. -/
theorem slotEq_clasp_clasp_hook {g f : ℕ} {v u : List Bool} :
    SlotEq (fun φ : ofList v ⟶ ofList u => {x : CobordismClass g f | PresentsHom φ x})
      (claspArcs (RibbonCat.cup true) (cap' true) ≫ claspArcs (RibbonCat.cup true) (cap' true) ≫
        hookPlatArcs (RibbonCat.cup true) (cap' true))
      (claspArcs (RibbonCat.cup true) (cap' true)) := by
  let X : RibbonCat := pt true ⊗ pt (!true)
  have hpair : ∀ σ B E, SlotEq (fun φ : ofList v ⟶ ofList u =>
      {x : CobordismClass g f | PresentsHom φ x})
        (LinkedRings.linkedPair (RibbonCat.cup true) (cap' true) σ B E) (clasp σ B E) :=
    LinkedRings.linkedPair_slotEq _ _ (θ := twist) twistApp_tensor
      (LinkedRings.cup_comp_twistSign true) presentsHom_ring_true
  have hF : IsEventFamily (fun φ : ofList v ⟶ ofList u =>
      {x : CobordismClass g f | PresentsHom φ x})
        (fun a => eventForm (λ_ X).inv (cap' true) a) :=
    ⟨_, _, _, _, fun a => .of_eq rfl⟩
  rw [claspArcs_comp_hookPlatArcs]
  refine (((((hF.claspHook (RibbonCat.cup true) (cap' true) hpair (pt true)).whiskerRight
    (pt (!true))).comp_right ((λ_ (pt true)).hom ▷ pt (!true))).comp_left _)).trans (.of_eq ?_)
  simp only [claspArcs, eventForm, X]
  monoidal

/-- **A hook presents the identity.** -/
theorem presentsWord_hook :
    PresentsWord (pairSigns 1) (pairSigns 1) hookPlat (idClass 1).1 := by
  obtain ⟨x, y, hx, hy⟩ := exists_rightInverse_clasp
  obtain ⟨u, hu, -⟩ := exists_presentsWord_of_readWord (n := 1) (m := 1) hookPlat
    isPath_hookPlat (new := [Sum.inl 0])
    (acc := [(1, Sum.inl 0, Sum.inr 0), (1, Sum.inr 0, Sum.inl 0)]) (A := fun _ _ => 1)
    (B := 0) rfl (List.Perm.refl _) (by decide)
  have hcomp := hu.comp hx
  have hp : IsPath (pairSigns 1) (claspSlabs 1) (pairSigns 1) := isPath_claspSlabs 1
  have hT := (ofWord_congr rfl hp isPath_claspSlabs_one).trans ofWord_claspSlabs_one
  have hm : PresentsHom (g := 1) (f := 1)
      (claspArcs (RibbonCat.cup true) (cap' true) ≫ claspArcs (RibbonCat.cup true) (cap' true) ≫
        hookPlatArcs (RibbonCat.cup true) (cap' true))
      (LagrangianClass.comp u x).1 :=
    ⟨_, (hp.append hp).append isPath_hookPlat, by
      refine (ofWord_append (hp.append hp) isPath_hookPlat).trans ?_
      refine ((congrArg (· ≫ _) (ofWord_append hp hp)).trans (Category.assoc _ _ _)).trans ?_
      exact congrArg₂ (· ≫ ·) hT (congrArg₂ (· ≫ ·) hT ofWord_hookPlat), hcomp⟩
  have hs := slotEq_clasp_clasp_hook (g := 1) (f := 1) (v := [true, false]) (u := [true, false])
    (𝟙_ RibbonCat) (𝟙_ RibbonCat) ((ρ_ _).inv ≫ (λ_ _).inv ▷ 𝟙_ RibbonCat)
    ((λ_ _).hom ▷ 𝟙_ RibbonCat ≫ (ρ_ _).hom)
  have hcl : ∀ φ : pt true ⊗ pt (!true) ⟶ pt true ⊗ pt (!true),
      ((ρ_ _).inv ≫ (λ_ _).inv ▷ 𝟙_ RibbonCat) ≫ (𝟙_ RibbonCat ◁ φ) ▷ 𝟙_ RibbonCat ≫
        ((λ_ _).hom ▷ 𝟙_ RibbonCat ≫ (ρ_ _).hom) = φ := fun φ => by monoidal
  erw [hcl, hcl] at hs
  obtain ⟨W, hW, e, hW'⟩ := (Set.ext_iff.1 hs _).1 hm
  have hux : CobordismClass.comp u.1 x.1 = x.1 :=
    hW'.eq_of_ofWord_eq hx fun _ _ => e.trans hT.symm
  have : u.1 = (idClass 1).1 := by
    rw [← CobordismClass.comp_identity u.1]
    show CobordismClass.comp u.1 (idClass 1).1 = _
    rw [← hy, ← CobordismClass.comp_assoc, hux]
  exact this ▸ hu

end FiniteTypeFoundations

end

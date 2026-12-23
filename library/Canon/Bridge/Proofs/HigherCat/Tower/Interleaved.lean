import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.Bridge.Proofs.HigherCat.Tower.PathHomotopy
import Canon.Bridge.Proofs.HigherCat.Tower.Shift
import Canon.Lemmas.HigherCat.CoherentTerminal
import Canon.Lemmas.HigherCat.LoopingPath
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Homotopy limits of towers with transitions given up to homotopy

The homotopy limit of a tower of Kan complexes only depends on the homotopy classes of the
transitions: two towers with homotopic transitions receive levelwise weak equivalences from a tower
of paths.  A map `e : X ⟶ P` of towers, with weak equivalences for transitions of `P`, a right
inverse up to homotopy at each stage and transitions of `X` that factor up to homotopy through
`e`, is then an equivalence of homotopy limits, whatever the factorisations are.

## Main results

* `HigherCat.Bridge.exists_tower_span`: towers with homotopic transitions.
* `HigherCat.Bridge.isWeakEquivalence_π_of_transitions`: a tower of weak equivalences.
* `HigherCat.Bridge.isWeakEquivalence_holim_postcomp`: the interleaving criterion.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite

namespace HigherCat.Bridge

variable (X P : ℕᵒᵖ ⥤ SSet.{u})

/-- The transition from the stage `m + 1` to the stage `m`. -/
abbrev transition (m : ℕ) : X.obj (op (m + 1)) ⟶ X.obj (op m) :=
  X.map (homOfLE (Nat.le_succ m)).op

/-- The projection to the bottom stage. -/
abbrev towerπ : towerHolim X ⟶ X.obj (op 0) :=
  coherentNat.evalAt (op 0) PUnit.unit

variable {X P}

/-- The projection commutes with maps of towers. -/
theorem postcomp_towerπ (β : X ⟶ P) :
    coherentNat.postcomp _ β ≫ towerπ P = towerπ X ≫ β.app (op 0) :=
  coherentNat.postcomp_evalAt β _ _

/-- Evaluation of paths at the two ends is the same up to homotopy. -/
theorem mk_pathSpace_ev (Z : SSet.{u}) :
    HomotopyClass.mk (pathSpace.ev Z 0) = HomotopyClass.mk (pathSpace.ev Z 1) :=
  HomotopyClass.mk_eq_of_homotopy
    { h := (β_ (pathSpace Z) Δ[1]).hom ≫ (ihom.ev Δ[1]).app Z
      h₀ := by
        rw [pathSpace.ev, ← Category.assoc]
        refine congrArg (· ≫ (ihom.ev Δ[1]).app Z) ?_
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
      h₁ := by
        rw [pathSpace.ev, ← Category.assoc]
        refine congrArg (· ≫ (ihom.ev Δ[1]).app Z) ?_
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }

/-- A tower and the tower with homotopic transitions receive levelwise weak equivalences from one
tower of Kan complexes, equal up to homotopy at the bottom. -/
theorem exists_tower_span (hX : ∀ j, SSet.KanComplex (X.obj j))
    (t' : ∀ m, X.obj (op (m + 1)) ⟶ X.obj (op m))
    (ht : ∀ m, HomotopyClass.mk (transition X m) = HomotopyClass.mk (t' m)) :
    ∃ (Y : ℕᵒᵖ ⥤ SSet.{u}) (a : Y ⟶ X)
      (b : Y ⟶ Functor.ofOpSequence (X := fun m => X.obj (op m)) t'),
      (∀ j, SSet.KanComplex (Y.obj j)) ∧ (∀ j, IsWeakEquivalence (a.app j)) ∧
        (∀ j, IsWeakEquivalence (b.app j)) ∧
          HomotopyClass.mk (a.app (op 0)) = HomotopyClass.mk (b.app (op 0)) := by
  have hG : ∀ m, ∃ G : pathSpace (X.obj (op (m + 1))) ⟶ pathSpace (X.obj (op m)),
      G ≫ pathSpace.ev _ 0 = pathSpace.ev _ 0 ≫ transition X m ∧
        G ≫ pathSpace.ev _ 1 = pathSpace.ev _ 1 ≫ t' m := fun m => by
    have : SSet.KanComplex (X.obj (op m)) := hX _
    exact exists_pathSpace_of_mk_eq
      ((HomotopyClass.mk_comp_congr_left (mk_pathSpace_ev _) _).trans
        (HomotopyClass.mk_comp_congr_right _ (ht m)))
  choose G hG₀ hG₁ using hG
  refine ⟨Functor.ofOpSequence (X := fun m => pathSpace (X.obj (op m))) G,
    NatTrans.ofOpSequence (fun m => pathSpace.ev _ 0) (fun m => ?_),
    NatTrans.ofOpSequence (fun m => pathSpace.ev _ 1) (fun m => ?_), fun j => ?_, fun j => ?_,
    fun j => ?_, mk_pathSpace_ev _⟩
  · rw [Functor.ofOpSequence_map_homOfLE_succ]
    exact hG₀ m
  · rw [Functor.ofOpSequence_map_homOfLE_succ, Functor.ofOpSequence_map_homOfLE_succ]
    exact hG₁ m
  · have : SSet.KanComplex (X.obj (op j.unop)) := hX _
    exact kanComplex_pathSpace (X.obj (op j.unop))
  · exact isWeakEquivalence_pathSpace_ev _ 0
  · exact isWeakEquivalence_pathSpace_ev _ 1

/-- The projection of the homotopy limit of a tower of weak equivalences is one. -/
theorem isWeakEquivalence_π_of_transitions (hP : ∀ j, SSet.KanComplex (P.obj j))
    (hw : ∀ m, IsWeakEquivalence (transition P m)) : IsWeakEquivalence (towerπ P) := by
  let z : ∀ j : ℕᵒᵖ, j ⟶ op 0 := fun j => (homOfLE (Nat.zero_le j.unop) : 0 ⟶ j.unop).op
  let β : P ⟶ (Functor.const ℕᵒᵖ).obj (P.obj (op 0)) :=
    { app := fun j => P.map (z j)
      naturality := fun i j f => by
        dsimp
        rw [Category.comp_id, ← P.map_comp]
        exact congrArg P.map (Subsingleton.elim _ _) }
  have hβ : ∀ j, IsWeakEquivalence (β.app j) := by
    rintro ⟨m⟩
    induction m with
    | zero =>
      change IsWeakEquivalence (P.map (z (op 0)))
      rw [show z (op 0) = 𝟙 _ from Subsingleton.elim _ _, P.map_id]
      exact isWeakEquivalence_id _
    | succ m ih =>
      change IsWeakEquivalence (P.map (z (op (m + 1))))
      rw [show z (op (m + 1)) = (homOfLE (Nat.le_succ m)).op ≫ z (op m) from
        Subsingleton.elim _ _, P.map_comp]
      exact (hw m).comp ih
  have h := (isWeakEquivalence_postcomp _ hβ hP fun _ => hP _).comp
    (isWeakEquivalence_evalAt_const z (P.obj (op 0)))
  rw [coherentNat.postcomp_evalAt] at h
  have e : β.app (op 0) = 𝟙 _ :=
    (congrArg P.map (Subsingleton.elim _ _)).trans (P.map_id _)
  rwa [e, Category.comp_id] at h

/-- The interleaving criterion. -/
theorem isWeakEquivalence_holim_postcomp (hX : ∀ j, SSet.KanComplex (X.obj j))
    (hP : ∀ j, SSet.KanComplex (P.obj j)) (hw : ∀ m, IsWeakEquivalence (transition P m))
    (e : X ⟶ P) (hs : ∀ m, ∃ s : P.obj (op m) ⟶ X.obj (op m),
      HomotopyClass.mk (s ≫ e.app (op m)) = HomotopyClass.mk (𝟙 _))
    (h : ∀ m, P.obj (op (m + 1)) ⟶ X.obj (op m))
    (ht : ∀ m, HomotopyClass.mk (transition X m) = HomotopyClass.mk (e.app (op (m + 1)) ≫ h m)) :
    IsWeakEquivalence (coherentNat.postcomp (𝟙_ (ℕᵒᵖ ⥤ SSet.{u})) e) := by
  -- the strictly interleaved towers
  let X' : ℕᵒᵖ ⥤ SSet.{u} := Functor.ofOpSequence fun m => e.app (op (m + 1)) ≫ h m
  let P' : ℕᵒᵖ ⥤ SSet.{u} := Functor.ofOpSequence fun m => h m ≫ e.app (op m)
  let e' : X' ⟶ P' := NatTrans.ofOpSequence (fun m => e.app (op m)) fun m => by
    rw [Functor.ofOpSequence_map_homOfLE_succ, Functor.ofOpSequence_map_homOfLE_succ]
    exact Category.assoc _ _ _
  let h' : succFunctor.op ⋙ P' ⟶ X' := NatTrans.ofOpSequence (fun m => h m) fun m => by
    change P'.map (homOfLE (Nat.le_succ (m + 1))).op ≫ h m = _
    rw [Functor.ofOpSequence_map_homOfLE_succ, Functor.ofOpSequence_map_homOfLE_succ]
    exact Category.assoc _ _ _
  have hXshift : Functor.whiskerLeft succFunctor.op e' ≫ h' = shiftMap X' := by
    refine NatTrans.ext (funext fun ⟨m⟩ => ?_)
    exact (Functor.ofOpSequence_map_homOfLE_succ (fun m => e.app (op (m + 1)) ≫ h m) m).symm
  have hPshift : h' ≫ e' = shiftMap P' := by
    refine NatTrans.ext (funext fun ⟨m⟩ => ?_)
    exact (Functor.ofOpSequence_map_homOfLE_succ (fun m => h m ≫ e.app (op m)) m).symm
  have hE : IsWeakEquivalence (coherentNat.postcomp (𝟙_ (ℕᵒᵖ ⥤ SSet.{u})) e') := by
    refine isWeakEquivalence_of_homotopyInverse _
      (towerRestrict P' ≫ coherentNat.postcomp _ h') ?_ ?_
    · rw [← Category.assoc, postcomp_towerRestrict]
      refine Eq.trans (congrArg HomotopyClass.mk ?_) (homotopyClass_towerRestrict_postcomp X')
      rw [← hXshift, coherentNat.postcomp_comp]
      exact Category.assoc _ _ _
    · refine Eq.trans (congrArg HomotopyClass.mk ?_) (homotopyClass_towerRestrict_postcomp P')
      rw [← hPshift, coherentNat.postcomp_comp]
      exact Category.assoc _ _ _
  -- the transitions of the new tower `P'`
  have hw' : ∀ m, IsWeakEquivalence (transition P' m) := fun m => by
    obtain ⟨s, hs⟩ := hs (m + 1)
    refine (hw m).of_homotopyClass_eq ?_
    rw [show transition P' m = h m ≫ e.app (op m) from
      Functor.ofOpSequence_map_homOfLE_succ _ m]
    have h1 : HomotopyClass.mk (e.app (op (m + 1)) ≫ transition P m) =
        HomotopyClass.mk (e.app (op (m + 1)) ≫ h m ≫ e.app (op m)) := by
      rw [← e.naturality]
      exact (HomotopyClass.mk_comp_congr_left (ht m) _).trans (congrArg _ (Category.assoc _ _ _))
    have h2 := HomotopyClass.mk_comp_congr_right s h1
    rw [← Category.assoc, ← Category.assoc] at h2
    refine Eq.trans ?_ (h2.trans ?_)
    · exact ((HomotopyClass.mk_comp_congr_left hs _).trans
        (congrArg _ (Category.id_comp _))).symm
    · exact (HomotopyClass.mk_comp_congr_left hs _).trans (congrArg _ (Category.id_comp _))
  -- comparison at the bottom stage
  obtain ⟨Y, a, b, hY, ha, hb, hab⟩ := exists_tower_span hX _ ht
  have hA := isWeakEquivalence_postcomp (𝟙_ (ℕᵒᵖ ⥤ SSet.{u})) ha hY hX
  have hB := isWeakEquivalence_postcomp (𝟙_ (ℕᵒᵖ ⥤ SSet.{u})) hb hY fun j => hX (op j.unop)
  have hright := hB.comp (hE.comp
    (isWeakEquivalence_π_of_transitions (P := P') (fun j => hP (op j.unop)) hw'))
  rw [postcomp_towerπ, ← Category.assoc, postcomp_towerπ, Category.assoc] at hright
  have hleft : IsWeakEquivalence
      (coherentNat.postcomp (𝟙_ (ℕᵒᵖ ⥤ SSet.{u})) a ≫ towerπ X ≫ e.app (op 0)) := by
    rw [← Category.assoc, postcomp_towerπ, Category.assoc]
    exact hright.of_homotopyClass_eq (HomotopyClass.mk_comp_congr_right _
      (HomotopyClass.mk_comp_congr_left hab _).symm)
  have hπe := hA.of_comp_left hleft
  rw [← postcomp_towerπ] at hπe
  exact (isWeakEquivalence_π_of_transitions hP hw).of_comp_right hπe

end HigherCat.Bridge

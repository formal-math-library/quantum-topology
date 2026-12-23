/-
Deep pure braids inserted in slots change presented classes by surgeries of their degree.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Delta.Insertion
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.DeepRemovable
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.PresentedSlots
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.WordBands
import Canon.Lemmas.Tangle.Ribbon.TwistBlock

/-!
# Deep insertion

A Brunnian word on parallel strands is inserted in a slot by a surgery of its degree.  So every
pure braid of that term of the lower central series may be inserted on all lists of bands
without changing the presented classes up to `Y_k`-equivalence.

## Main results

* `FiniteTypeFoundations.mem_removable_presentedUpTo`: deep braids are removable.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat
open Autonomous.WordCat (Slab IsPath)
open FiniteTypeFoundations.LinkedRings
open Canon (BraidWord)
open Canon.BraidGroup (ofWord toPerm pureBraidGroup)
open Canon.SlabTangle (IsRealised)

noncomputable section

namespace FiniteTypeFoundations

/-- The slabs of a word on strands of one sign between passive strands. -/
theorem braidSlabs_const {m : ℕ} (l r : List Bool) (b : Bool) : ∀ w : BraidWord m,
    braidSlabs l r w (fun _ => b) = ((crossingSlabs (positions w) (List.replicate m b)).map
      (Slab.addLeft l)).map (Slab.addRight r)
  | [] => rfl
  | a :: w => by
    have hp : ∀ v : List (ℕ × Bool), permuteBy v (List.replicate m b) = List.replicate m b := by
      intro v
      induction v with
      | nil => rfl
      | cons c v ih => show permuteBy v (swapAt c.1 _) = _; rw [swapAt_replicate]; exact ih
    have e : positions (a :: w) = positions w ++ [((a.1 : ℕ), a.2)] := by simp [positions]
    have hi : (a.1 : ℕ) + 1 < m := by have := a.1.isLt; omega
    rw [e, crossingSlabs_append, hp, List.map_append, List.map_append, ← braidSlabs_const l r b w]
    show braidSlabs l r w ((fun _ => b) ∘ _) ++ _ = _
    simp [crossingSlabs, crossingSlab, Slab.addLeft, Slab.addRight, List.getD_eq_getElem?_getD,
      hi, Nat.lt_of_succ_lt hi, List.map_const', Function.comp_def]

variable {g f : ℕ} {v u : List Bool}

/-- **A realised word in a slot is a surgery.** -/
theorem PresentsHom.exists_insert {N : ℕ} (hN : 0 < N) {w : BraidWord (N + 2)}
    (hw : IsRealised N w) (hp : toPerm (ofWord w) = 1) {L R : RibbonCat} (b : Bool)
    (a : ofList v ⟶ (L ⊗ prodList (List.replicate (N + 2) (pt b))) ⊗ R)
    (c : (L ⊗ prodList (List.replicate (N + 2) (pt b))) ⊗ R ⟶ ofList u)
    {x : CobordismClass g f} (h : PresentsHom (a ≫ c) x) :
    ∃ y, PresentsHom
        (a ≫ (L ◁ pureMap (ofWord w) (List.replicate (N + 2) (pt b))) ▷ R ≫ c) y ∧
      YkEquivalent N x y := by
  set s := strandsIso b (N + 2)
  obtain ⟨k, S, t, t', ht, ht', hS, hx⟩ := h.exists_isClassOf
  let l : List Bool := L
  let r : List Bool := R
  let colm : Fin (N + 2) → Bool := fun _ => b
  have hco : List.ofFn colm = List.replicate (N + 2) b := List.ofFn_const ..
  let mid : List Bool := l ++ List.replicate (N + 2) b ++ r
  obtain ⟨W₁, h₁, e₁⟩ := exists_ofWord_eq (v := v) (u := mid)
    (show ofList v ⟶ (L ⊗ ofList (List.replicate (N + 2) b)) ⊗ R from a ≫ (L ◁ s.hom) ▷ R)
  obtain ⟨W₂, h₂, e₂⟩ := exists_ofWord_eq (v := mid) (u := u)
    (show (L ⊗ ofList (List.replicate (N + 2) b)) ⊗ R ⟶ ofList u from (L ◁ s.inv) ▷ R ≫ c)
  have hmid := isPath_crossingSlabs_replicate b (positions w) (N := N + 2) fun d hd =>
    lt_of_mem_positions hd
  have hl := hmid.addLeft l
  have hr : IsPath mid (((crossingSlabs (positions w) (List.replicate (N + 2) b)).map
      (Slab.addLeft l)).map (Slab.addRight r)) mid := hl.addRight r
  have hs : RibbonCat.ofWord (W₁ ++ W₂) (h₁.append h₂) = a ≫ c := by
    refine (ofWord_append h₁ h₂).trans ?_
    rw [e₁, e₂]
    show (a ≫ (L ◁ s.hom) ▷ R) ≫ (L ◁ s.inv) ▷ R ≫ c = a ≫ c
    rw [Category.assoc, ← Category.assoc ((L ◁ s.hom) ▷ R), ← comp_whiskerRight,
      ← MonoidalCategory.whiskerLeft_comp, s.hom_inv_id, MonoidalCategory.whiskerLeft_id,
      id_whiskerRight, Category.id_comp]
  have hm : pureMap (Canon.BraidGroup.ofWord w) (List.replicate (N + 2) (pt b)) =
      s.hom ≫ RibbonCat.ofWord _ hmid ≫ s.inv := by
    rw [← wordMap_positions_eq_pureMap hp (List.length_replicate ..)]
    exact wordMap_eq (crossTo_replicate b (positions w) fun d hd => lt_of_mem_positions hd)
  have hins : RibbonCat.ofWord _ ((h₁.append hr).append h₂) =
      a ≫ (L ◁ pureMap (Canon.BraidGroup.ofWord w) (List.replicate (N + 2) (pt b))) ▷ R ≫ c := by
    have e : RibbonCat.ofWord _ hr = (show (L ⊗ ofList (List.replicate (N + 2) b)) ⊗ R ⟶
        (L ⊗ ofList (List.replicate (N + 2) b)) ⊗ R from (L ◁ RibbonCat.ofWord _ hmid) ▷ R) :=
      (ofWord_map_addRight r hl hr).trans (congrArg (· ▷ ofList r) (ofWord_map_addLeft l hmid hl))
    rw [ofWord_append (h₁.append hr) h₂, ofWord_append h₁ hr, e₁, e₂, e, hm]
    show ((a ≫ (L ◁ s.hom) ▷ R) ≫ (L ◁ RibbonCat.ofWord _ hmid) ▷ R) ≫ (L ◁ s.inv) ▷ R ≫ c = _
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
  have h₁' : IsPath v W₁ (l ++ List.ofFn colm ++ r) := by rw [hco]; exact h₁
  have h₂' : IsPath (l ++ List.ofFn colm ++ r) W₂ u := by rw [hco]; exact h₂
  rw [← hs, FramedHom.Stacking.real_ofWord] at hS
  obtain ⟨B, M, M', -, hM, hB, -, -, hBc, hY, -⟩ :=
    exists_insertion hN hw (S := S) (colm := colm) (by obtain ⟨B, M, hB, -⟩ := id hx
                                                       exact hB.hasStandardEnds) hx h₁' h₂' hS
  refine ⟨Quot.mk _ M', presentsHom_of_isClassOf hB ?_ ht ht',
    Relation.EqvGen.rel _ _ ⟨M, M', hM, rfl, hY⟩⟩
  rw [← hins, FramedHom.Stacking.real_ofWord]
  rw [braidSlabs_const] at hBc
  exact hBc _

variable {n : ℕ}

/-- The linear tree braid may be removed from parallel strands. -/
theorem slotEq_brunnian (hn : 1 ≤ n) :
    SlotEq (presentedUpTo g f n (v := v) (u := u))
      (pureMap (Canon.BraidGroup.ofWord (BraidWord.brunnianWord n))
        (List.replicate (n + 2) (pt false))) (𝟙 _) := by
  intro L R a c
  set w := BraidWord.brunnianWord n
  have hp : toPerm (Canon.BraidGroup.ofWord w) = 1 := toPerm_brunnian n
  have hp' : toPerm (Canon.BraidGroup.ofWord (BraidWord.invWord w)) = 1 := by
    rw [BraidWord.braid_invWord, map_inv, hp, inv_one]
  have e₁ : a ≫ (L ◁ 𝟙 (prodList (List.replicate (n + 2) (pt false)))) ▷ R ≫ c = a ≫ c := by
    simp
  refine Set.ext fun z => ⟨fun ⟨y, hy, hz⟩ => ?_, fun ⟨x, hx, hz⟩ => ?_⟩
  · obtain ⟨x, hx, hxy⟩ := PresentsHom.exists_insert hn
      (Canon.SlabTangle.isRealised_invWord_brunnianWord n) hp' false
      (a ≫ (L ◁ pureMap (Canon.BraidGroup.ofWord w) (List.replicate (n + 2) (pt false))) ▷ R) c
      (x := y) (by rw [Category.assoc]; exact hy)
    refine ⟨x, ?_, Relation.EqvGen.trans _ _ _ hz hxy⟩
    rw [e₁]
    convert hx using 1
    rw [BraidWord.braid_invWord, Category.assoc, ← comp_whiskerRight_assoc,
      ← MonoidalCategory.whiskerLeft_comp,
      (pureMap_comp_inv hp (L := List.replicate (n + 2) (pt false)) (by simp)).1]
    simp
  · rw [e₁] at hx
    obtain ⟨y, hy, hxy⟩ := PresentsHom.exists_insert hn
      (Canon.SlabTangle.isRealised_brunnianWord n) hp false a c hx
    exact ⟨y, hy, Relation.EqvGen.trans _ _ _ hz hxy⟩

/-- **Deep pure braids are removable for the presented classes up to `Y_k`-equivalence.** -/
theorem mem_removable_presentedUpTo (hn : 1 ≤ n) {m : ℕ} {x : pureBraidGroup m}
    (hx : x ∈ (⊤ : Subgroup (pureBraidGroup m)).lowerCentralSeries n) :
    (x : Canon.BraidGroup m) ∈ removable (presentedUpTo g f n (v := v) (u := u)) m :=
  letI : LeftRigidCategory RibbonCat := BraidedCategory.leftRigidCategoryOfRightRigidCategory
  mem_removable_of_mem_lowerCentralSeries (η := cup false) (ev := cap' false) (θ := twist)
    twistApp_tensor (LinkedRings.cup_comp_twistSign false)
    (fun e σ X => presentedUpTo_ring e σ X) hn (slotEq_brunnian hn) hx

end FiniteTypeFoundations

end

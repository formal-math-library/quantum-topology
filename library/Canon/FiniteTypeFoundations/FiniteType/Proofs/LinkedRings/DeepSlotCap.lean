/-
Slot caps of deep braids beside the product are surgeries of their degree.
-/
import Canon.Bridge.Proofs.Braid.Pure
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.SlotCapTensor
import Canon.FiniteTypeFoundations.FiniteType.Proofs.BorromeanWindows.WordFields
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.DeepInsertion

/-!
# Slot caps of deep braids

The word of the product beside a slot cap has the braid on parallel strands, the left legs of the
cups.  A deep braid there is removed up to a surgery of its degree.

## Main results

* `FiniteTypeFoundations.ykEquivalent_slotCap`: the slot cap of a deep braid beside the product is
  equivalent to that of the trivial braid.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat Braid
open Autonomous.WordCat (Slab IsPath)
open FiniteTypeFoundations.LinkedRings

noncomputable section

namespace FiniteTypeFoundations

/-- An end moved to the left over those before it. -/
theorem permuteBy_descend {α : Type*} (A : List α) (x : α) : ∀ (B C : List α),
    permuteBy ((List.range B.length).map fun i => (A.length + B.length - 1 - i, true))
      (A ++ B ++ x :: C) = A ++ x :: B ++ C := by
  intro B
  induction B using List.reverseRecOn with
  | nil => intro C; simp [permuteBy]
  | append_singleton B y ih =>
    intro C
    have hr : (List.range (B ++ [y]).length).map
          (fun i => (A.length + (B ++ [y]).length - 1 - i, true)) =
        ((A ++ B).length, true) ::
          (List.range B.length).map fun i => (A.length + B.length - 1 - i, true) := by
      simp [List.range_succ_eq_map, Function.comp_def]
      exact fun i hi => by omega
    rw [hr]
    show permuteBy _ (swapAt (A ++ B).length _) = _
    rw [show A ++ (B ++ [y]) ++ x :: C = (A ++ B) ++ y :: x :: C by simp, swapAt_append,
      show (A ++ B) ++ x :: y :: C = A ++ B ++ x :: (y :: C) from rfl, ih]
    simp

/-- The gathering crossings bring the left legs of the cups to the left. -/
theorem permuteBy_gatherLegs_pairSigns : ∀ m : ℕ,
    permuteBy (gatherLegs m) (pairSigns m) =
      List.replicate m true ++ List.replicate m false
  | 0 => rfl
  | m + 1 => by
    have hg : gatherLegs (m + 1) = gatherLegs m ++
        (List.range m).map fun i => (2 * m - 1 - i, true) := by
      simp [gatherLegs, List.range_succ]
    rw [hg, permuteBy_append, pairSigns_add,
      (crossingSlabs_append_right (pairSigns 1) (gatherLegs m) (pairSigns m) fun c hc => by
        rw [length_pairSigns]; exact lt_of_mem_gatherLegs hc).2,
      permuteBy_gatherLegs_pairSigns m]
    have h := permuteBy_descend (List.replicate m true) true (List.replicate m false) [false]
    simp only [List.length_replicate, ← two_mul] at h
    rw [show pairSigns 1 = [true, false] from rfl, h, List.replicate_succ' (n := m) (a := true),
      List.replicate_succ' (n := m) (a := false)]
    simp

variable {g m : ℕ}

/-- The word of the product beside a slot cap has the braid in a slot of parallel strands. -/
theorem exists_slot_slotCap (g m : ℕ) :
    ∃ (L R : RibbonCat)
      (a : ofList (pairSigns g) ⟶ (L ⊗ prodList (List.replicate m (pt true))) ⊗ R)
      (c : (L ⊗ prodList (List.replicate m (pt true))) ⊗ R ⟶ ofList (pairSigns (g + m))),
      ∀ (p : ↥(PureBraidGroup m)) (X : LagrangianClass m 0), IsSlotCap ↑p X →
        PresentsHom (a ≫ (L ◁ pureMap (Bridge.Braid.groupEquiv m p.1)
          (List.replicate m (pt true))) ▷ R ≫ c) (LagrangianClass.tensor (idClass g) X).1 := by
  obtain ⟨Wg, hWg⟩ := exists_presentsWord (idClass g)
  let s := strandsIso true m
  let R : List Bool := List.replicate m false
  let P : List Bool := List.replicate m true
  have hN : permuteBy (gatherLegs m) (pairSigns m) = P ++ R := permuteBy_gatherLegs_pairSigns m
  have hlen : ∀ c ∈ gatherLegs m, c.1 + 1 < (pairSigns m).length := fun c hc => by
    rw [length_pairSigns]; exact lt_of_mem_gatherLegs hc
  have hgather : IsPath [] (cupSlabs m ++ crossingSlabs (gatherLegs m) (pairSigns m)) (P ++ R) :=
    hN ▸ (isPath_cupSlabs m).append (isPath_crossingSlabs _ hlen)
  have hlenN : (P ++ R).length = 2 * m := by simp [P, R, two_mul]
  have hundo : IsPath (P ++ R) (crossingSlabs (undoCrossings (gatherLegs m)) (P ++ R))
      (pairSigns m) := by
    have h := isPath_crossingSlabs (undoCrossings (gatherLegs m)) (M := P ++ R) fun c hc => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
      rw [hlenN]
      exact lt_of_mem_gatherLegs (c := d) (List.mem_reverse.1 hd)
    rwa [← hN, permuteBy_undoCrossings, hN] at h
  have h₁ := hgather.addLeft (pairSigns g)
  have hg : IsPath (pairSigns g ++ pairSigns m) (Wg.map (Slab.addRight (pairSigns m)))
      (pairSigns g ++ pairSigns m) := hWg.isPath.addRight _
  have h₂ := (hundo.addLeft (pairSigns g)).append hg
  have p₁ : IsPath (pairSigns g)
      ((cupSlabs m ++ crossingSlabs (gatherLegs m) (pairSigns m)).map
        (Slab.addLeft (pairSigns g))) ((pairSigns g ++ P) ++ R) := by
    simpa [List.append_assoc] using h₁
  have p₂ : IsPath ((pairSigns g ++ P) ++ R)
      ((crossingSlabs (undoCrossings (gatherLegs m)) (P ++ R)).map (Slab.addLeft (pairSigns g)) ++
        Wg.map (Slab.addRight (pairSigns m))) (pairSigns (g + m)) := by
    rw [pairSigns_add]; simpa [List.append_assoc] using h₂
  refine ⟨(pairSigns g : List Bool), R,
    (show ofList (pairSigns g) ⟶ (ofList (pairSigns g) ⊗ ofList P) ⊗ ofList R from ofWord _ p₁) ≫
      (ofList (pairSigns g) ◁ s.inv) ▷ ofList R,
    (ofList (pairSigns g) ◁ s.hom) ▷ ofList R ≫
      (show (ofList (pairSigns g) ⊗ ofList P) ⊗ ofList R ⟶ ofList (pairSigns (g + m))
        from ofWord _ p₂),
    fun p X hX => ?_⟩
  obtain ⟨v, hv, hX⟩ := hX
  rw [IsPlatClass, ← capWord, platSlabs_zero] at hX
  have hvp : BraidGroup.mk m (FreeGroup.mk v) ∈ PureBraidGroup m := hv ▸ p.2
  have hmid := isPath_crossingSlabs_replicate true (positions v) (N := m) fun d hd =>
    lt_of_mem_positions hd
  obtain ⟨hr, hP⟩ := crossingSlabs_append_right R (positions v) P fun d hd => by
    simpa [P] using lt_of_mem_positions hd
  have hmap : s.inv ≫ pureMap (Bridge.Braid.groupEquiv m p.1) (List.replicate m (pt true)) ≫
      s.hom = ofWord _ hmid := by
    rw [← hv, groupEquiv_mk, ← wordMap_positions_eq_pureMap
      (by rw [← groupEquiv_mk, toPerm_groupEquiv]; exact PureBraidGroup.mem_iff.1 hvp)
      (List.length_replicate ..)]
    rw [wordMap_eq (crossTo_replicate true (positions v) fun d hd => lt_of_mem_positions hd)]
    simp [s]
  have hT := (hWg.tensor (y := X) hX)
  have hA := hmid.addLeft (pairSigns g)
  have hB : IsPath ((pairSigns g ++ P) ++ R)
      (((crossingSlabs (positions v) P).map (Slab.addLeft (pairSigns g))).map (Slab.addRight R))
      ((pairSigns g ++ P) ++ R) := hA.addRight R
  refine ⟨_, (p₁.append hB).append p₂, ?_, hT.congr ((p₁.append hB).append p₂) fun _ => ?_⟩
  · rw [ofWord_append (p₁.append hB) p₂, ofWord_append p₁ hB,
      show ofWord _ hB = (ofList (pairSigns g) ◁ ofWord _ hmid) ▷ ofList R from
        (ofWord_map_addRight R hA hB).trans
          (congrArg (· ▷ ofList R) (ofWord_map_addLeft _ hmid hA)), ← hmap]
    simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
    have assoc : ∀ {A B C D E F : RibbonCat} (f₁ : A ⟶ B) (f₂ : B ⟶ C) (f₃ : C ⟶ D)
        (f₄ : D ⟶ E) (f₅ : E ⟶ F),
        (f₁ ≫ f₂ ≫ f₃ ≫ f₄) ≫ f₅ = (f₁ ≫ f₂) ≫ f₃ ≫ f₄ ≫ f₅ := by simp
    exact assoc _ _ _ _ _
  · refine ofWord_congr ?_ _ _
    rw [capWord, crossingSlabs_append, crossingSlabs_append, permuteBy_append, hN, hr,
      hP, show permuteBy (positions v) P = P from permuteBy_positions_of_mem hvp (by simp [P])]
    simp [List.map_map, Function.comp_def, Slab.addLeft, Slab.addRight, List.append_assoc]

/-- **The slot cap of a deep braid beside the product** is equivalent to the trivial one. -/
theorem ykEquivalent_slotCap (k : ℕ+) {c : ↥(PureBraidGroup m)}
    {X X₁ : LagrangianClass m 0} (hc : c ∈ pureLCS m k) (hX : IsSlotCap ↑c X)
    (hX₁ : IsSlotCap 1 X₁) :
    YkEquivalent k (LagrangianClass.tensor (idClass g) X).1
      (LagrangianClass.tensor (idClass g) X₁).1 := by
  obtain ⟨L, R, a, b, key⟩ := exists_slot_slotCap g m
  have h := Subgroup.mem_map_of_mem (PureBraidGroup m).subtype hc
  rw [Subgroup.map_lowerCentralSeries, ← MonoidHom.range_eq_map, Subgroup.range_subtype] at h
  have h' := Braid.mem_lowerCentralSeries_pure_iff.1 h
  rw [← Subgroup.range_subtype (Canon.BraidGroup.pureBraidGroup m), MonoidHom.range_eq_map,
    ← Subgroup.map_lowerCentralSeries] at h'
  obtain ⟨x, hx, e⟩ := h'
  have hmem : (LagrangianClass.tensor (idClass g) X).1 ∈ presentedUpTo (g + m) g k
      (a ≫ (L ◁ pureMap (x : Canon.BraidGroup m) (List.replicate m (pt true))) ▷ R ≫ b) :=
    ⟨_, by rw [show (x : Canon.BraidGroup m) = _ from e]; exact key c X hX,
      Relation.EqvGen.refl _⟩
  rw [((mem_removable.1 (mem_removable_presentedUpTo (g := g + m) (f := g)
    (v := pairSigns g) (u := pairSigns (g + m)) k.pos hx)).2 _ List.length_replicate) L R a b]
    at hmem
  obtain ⟨y, hy, hXy⟩ := hmem
  have h₁ := key 1 X₁ hX₁
  rw [OneMemClass.coe_one, map_one, pureMap_one List.length_replicate] at h₁
  obtain ⟨W, hW, eW, hy⟩ := hy
  obtain ⟨W', hW', eW', h₁⟩ := h₁
  exact (hy.eq_of_ofWord_eq h₁ fun _ _ => eW.trans eW'.symm) ▸ hXy

end FiniteTypeFoundations

end

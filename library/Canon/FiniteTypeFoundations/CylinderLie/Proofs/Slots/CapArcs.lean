/-
The word of a slot cap as arcs with a braid on their gathered legs.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.LegsGather
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.ClaspLine
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.DeepSlotCap

/-!
# Slot caps as arcs

The gathering crossings of a slot cap are the gathering of the first legs of arcs, so the word of
the cap with its row of clasps is the arcs with the braid on their first legs, each clasped.

## Main definitions

* `FiniteTypeFoundations.arcsIso`: the arcs of signs `+ -` as a word of signs.

## Main results

* `FiniteTypeFoundations.ofWord_capWord_claspSlabs`.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat Braid ArtinFamily
open Autonomous.WordCat (Slab IsPath)
open Braid.BraidGroup (σNat σNat_rel)
open FiniteTypeFoundations.LinkedRings

noncomputable section

namespace FiniteTypeFoundations

/-- A strand crossing over those after it. -/
def sweepLeg (n : ℕ) : List (ℕ × Bool) :=
  (List.range n).map fun i => (i, true)

theorem sweepLeg_succ (n : ℕ) : sweepLeg (n + 1) = (0, true) :: shiftBy 1 (sweepLeg n) := by
  simp [sweepLeg, shiftBy, List.range_succ_eq_map, Function.comp_def]

/-- A strand swept over parallel ones ends after them. -/
theorem permuteBy_sweepLeg (a b : Bool) : ∀ n : ℕ,
    permuteBy (sweepLeg n) (a :: List.replicate n b) = List.replicate n b ++ [a]
  | 0 => rfl
  | n + 1 => by
    rw [sweepLeg_succ]
    show permuteBy (shiftBy 1 (sweepLeg n)) (b :: a :: List.replicate n b) = _
    have e : permuteBy (shiftBy 1 (sweepLeg n)) (b :: a :: List.replicate n b) =
        b :: permuteBy (sweepLeg n) (a :: List.replicate n b) :=
      permuteBy_shiftBy (sweepLeg n) [b] _
    rw [e, permuteBy_sweepLeg a b n]
    rfl

/-- **The sweep of a strand is the braiding.** -/
theorem ofWord_sweepLeg (a b : Bool) : ∀ (n : ℕ)
    (h : IsPath (a :: List.replicate n b) (crossingSlabs (sweepLeg n) (a :: List.replicate n b))
      (List.replicate n b ++ [a])),
    ofWord _ h = (show ofList (a :: List.replicate n b) ⟶ ofList (List.replicate n b ++ [a]) from
      (β_ (pt a) (ofList (List.replicate n b))).hom)
  | 0, h => by
    show 𝟙 (ofList [a]) = (β_ (pt a) (𝟙_ RibbonCat)).hom
    rw [braiding_tensorUnit_right]
    exact (Iso.hom_inv_id (ρ_ (pt a))).symm
  | n + 1, h => by
    have hS : crossingSlabs (sweepLeg (n + 1)) (a :: List.replicate (n + 1) b) =
        [(⟨[], .box (true, a, b), List.replicate n b⟩ : Slab RibbonCat.sig)] ++
          (crossingSlabs (sweepLeg n) (a :: List.replicate n b)).map (Slab.addLeft [b]) := by
      rw [sweepLeg_succ]
      show crossingSlab 0 true _ ::
        crossingSlabs (shiftBy 1 (sweepLeg n)) (b :: a :: List.replicate n b) = _
      rw [← crossingSlabs_append_left [b] (sweepLeg n) (a :: List.replicate n b) fun c hc => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
        simpa using List.mem_range.1 hi]
      rfl
    have p : IsPath (a :: b :: List.replicate n b)
        [(⟨[], .box (true, a, b), List.replicate n b⟩ : Slab RibbonCat.sig)]
        (b :: a :: List.replicate n b) := by
      repeat' first | rfl | constructor
    have q : IsPath (a :: List.replicate n b)
        (crossingSlabs (sweepLeg n) (a :: List.replicate n b)) (List.replicate n b ++ [a]) := by
      have := isPath_crossingSlabs (sweepLeg n) (M := a :: List.replicate n b) fun c hc => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
        simpa using List.mem_range.1 hi
      rwa [permuteBy_sweepLeg] at this
    have q' := q.addLeft [b]
    refine (ofWord_congr hS h (p.append q')).trans ?_
    refine (ofWord_append p q').trans ?_
    rw [ofWord_map_addLeft [b] q q', ofWord_sweepLeg a b n q]
    have h1 : ofWord _ p = (show ofList (a :: b :: List.replicate n b) ⟶
        ofList (b :: a :: List.replicate n b) from
        (β_ (pt a) (pt b)).hom ▷ ofList (List.replicate n b)) := by
      refine (ofWord_singleton [] (.box (true, a, b)) (List.replicate n b) p).trans ?_
      rw [braiding_pt_pt]
      refine (id_whiskerLeft _).trans ?_
      simp
      rfl
    rw [h1]
    show _ = (β_ (pt a) (pt b ⊗ ofList (List.replicate n b))).hom
    rw [BraidedCategory.braiding_tensor_right_hom]
    have u₁ : (α_ (pt a) (pt b) (ofList (List.replicate n b))).inv =
        𝟙 (ofList (a :: b :: List.replicate n b)) := rfl
    have u₂ : (α_ (pt b) (pt a) (ofList (List.replicate n b))).hom =
        𝟙 (ofList (b :: a :: List.replicate n b)) := rfl
    have u₃ : (α_ (pt b) (ofList (List.replicate n b)) (pt a)).inv =
        𝟙 (ofList (b :: (List.replicate n b ++ [a]))) := rfl
    rw [u₁, u₂, u₃]
    exact ((Category.id_comp _).trans (congrArg (_ ≫ ·)
      ((Category.id_comp _).trans (Category.comp_id _)))).symm

/-- Sweep crossings are in range. -/
theorem lt_of_mem_sweepLeg {n : ℕ} {c : ℕ × Bool} (h : c ∈ sweepLeg n) : c.1 < n := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
  exact List.mem_range.1 hi

/-- The product of a sweep. -/
theorem wordProd_sweepLeg {G : Type*} [Group G] (s : ℕ → G) : ∀ n : ℕ,
    wordProd s (sweepLeg n) = descProd s n
  | 0 => rfl
  | n + 1 => by
    rw [show sweepLeg (n + 1) = sweepLeg n ++ [(n, true)] by simp [sweepLeg, List.range_succ],
      wordProd_append, wordProd_sweepLeg s n]
    simp [wordProd, descProd]

/-- The arcs of signs `+ -` as a word of signs. -/
def arcsIso : ∀ m, arcsObj (pt true) (pt false) m ≅ ofList (pairSigns m)
  | 0 => Iso.refl _
  | m + 1 => show (pt true ⊗ pt false) ⊗ arcsObj (pt true) (pt false) m ≅
      (pt true ⊗ pt false) ⊗ ofList (pairSigns m) from
    whiskerLeftIso (pt true ⊗ pt false) (arcsIso m)

/-- The cups are the arcs. -/
theorem ofWord_cupSlabs : ∀ (m : ℕ) (h : IsPath [] (cupSlabs m) (pairSigns m)),
    ofWord _ h = cupsMany (cup true) m ≫ (arcsIso m).hom
  | 0, h => by
    show 𝟙 (𝟙_ RibbonCat) = 𝟙 (𝟙_ RibbonCat) ≫ 𝟙 (𝟙_ RibbonCat)
    exact (Category.id_comp _).symm
  | m + 1, h => by
    have p : IsPath [] [(⟨[], .cup true, []⟩ : Slab RibbonCat.sig)] [true, false] := by
      repeat' first | rfl | constructor
    have q := (isPath_cupSlabs m).addLeft [true, false]
    have e : cupSlabs (m + 1) = [(⟨[], .cup true, []⟩ : Slab RibbonCat.sig)] ++
        (cupSlabs m).map (Slab.addLeft [true, false]) := by
      rw [Nat.add_comm, cupSlabs_add]
      rfl
    refine (ofWord_congr e h (p.append q)).trans ?_
    refine (ofWord_append p q).trans ?_
    rw [ofWord_map_addLeft _ (isPath_cupSlabs m) q, ofWord_cupSlabs m (isPath_cupSlabs m)]
    have key : ∀ {P A B : RibbonCat} (u : 𝟙_ RibbonCat ⟶ P) (c : 𝟙_ RibbonCat ⟶ A) (k : A ⟶ B),
        ((λ_ (𝟙_ RibbonCat)).inv ≫ u ▷ 𝟙_ RibbonCat) ≫ P ◁ (c ≫ k) =
          ((λ_ (𝟙_ RibbonCat)).inv ≫ (u ⊗ₘ c)) ≫ P ◁ k := fun u c k => by
      simp [MonoidalCategory.tensorHom_def]
    exact key (cup true) (cupsMany (cup true) m) (arcsIso m).hom

/-- The rows of clasps of arcs. -/
theorem claspMany_eq_claspLine : ∀ m : ℕ,
    claspMany (cup true) (cap' true) m = (arcsIso m).hom ≫ claspLine m ≫ (arcsIso m).inv
  | 0 => ((Category.id_comp _).trans (Category.id_comp _)).symm
  | m + 1 => by
    show (claspArcs (cup true) (cap' true) ⊗ₘ claspMany (cup true) (cap' true) m) =
      (pt true ⊗ pt false) ◁ (arcsIso m).hom ≫
        (claspArcs (cup true) (cap' true) ⊗ₘ claspLine m) ≫
          (pt true ⊗ pt false) ◁ (arcsIso m).inv
    rw [claspMany_eq_claspLine m]
    simp [← id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom]

/-- One more arc in the gathering. -/
theorem gather_step {t f A A' S S' T T' : RibbonCat} (I : A ≅ A') (G : A ≅ S ⊗ T) (σ : S ≅ S')
    (τ : T ≅ T') :
    (t ⊗ f) ◁ (I.inv ≫ G.hom ≫ (σ.hom ⊗ₘ τ.hom)) ≫
        ((α_ t f (S' ⊗ T')).hom ≫ t ◁ (α_ f S' T').inv) ≫ t ◁ ((β_ f S').hom ▷ T') ≫
          t ◁ (α_ S' f T').hom ≫ (α_ t S' (f ⊗ T')).inv =
      (t ⊗ f) ◁ I.inv ≫ (whiskerLeftIso (t ⊗ f) G ≪≫ α_ t f (S ⊗ T) ≪≫ whiskerLeftIso t
        ((α_ f S T).symm ≪≫ whiskerRightIso (β_ f S) T ≪≫ α_ S f T) ≪≫
          (α_ t S (f ⊗ T)).symm).hom ≫ (t ◁ σ.hom ⊗ₘ f ◁ τ.hom) := by
  have e : f ◁ σ.hom ≫ (β_ f S').hom = (β_ f S).hom ≫ σ.hom ▷ f :=
    BraidedCategory.braiding_naturality_right f σ.hom
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    MonoidalCategory.tensorHom_def]
  calc _ = (t ⊗ f) ◁ I.inv ≫ (t ⊗ f) ◁ G.hom ⊗≫
        t ◁ ((f ◁ σ.hom ≫ (β_ f S').hom) ▷ T) ⊗≫ (t ⊗ S' ⊗ f) ◁ τ.hom ⊗≫ 𝟙 _ := by
        simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
        have x : t ◁ (β_ f S').hom ▷ T ≫ t ◁ (S' ⊗ f) ◁ τ.hom =
            t ◁ (f ⊗ S') ◁ τ.hom ≫ t ◁ (β_ f S').hom ▷ T' := by
          rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
            whisker_exchange]
        calc _ = (t ⊗ f) ◁ I.inv ≫ (t ⊗ f) ◁ G.hom ⊗≫ t ◁ (f ◁ σ.hom) ▷ T ⊗≫
              (t ◁ (f ⊗ S') ◁ τ.hom ≫ t ◁ (β_ f S').hom ▷ T') ⊗≫ 𝟙 _ := by monoidal
          _ = _ := by rw [← x]; monoidal
    _ = _ := by rw [e]; monoidal

/-- **The gathering crossings are the gathering of the first legs.** -/
theorem ofWord_gatherLegs : ∀ (n : ℕ)
    (h : IsPath (pairSigns n) (crossingSlabs (gatherLegs n) (pairSigns n))
      (List.replicate n true ++ List.replicate n false)),
    ofWord _ h = (show ofList (pairSigns n) ⟶
        ofList (List.replicate n true) ⊗ ofList (List.replicate n false) from
      (arcsIso n).inv ≫ (gatherIso (pt true) (pt false) n).hom ≫
        ((strandsIso true n).hom ⊗ₘ (strandsIso false n).hom))
  | 0, h => by
    show 𝟙 (𝟙_ RibbonCat) = 𝟙 (𝟙_ RibbonCat) ≫ (λ_ (𝟙_ RibbonCat)).inv ≫
      (𝟙 (𝟙_ RibbonCat) ⊗ₘ 𝟙 (𝟙_ RibbonCat))
    rw [id_tensorHom_id, Category.comp_id, Category.id_comp]
    rfl
  | n + 1, h => by
    have hlen : ∀ c ∈ gatherLegs n, c.1 + 1 < (pairSigns n).length := fun c hc => by
      rw [length_pairSigns]; exact lt_of_mem_gatherLegs hc
    have q : IsPath (pairSigns n) (crossingSlabs (gatherLegs n) (pairSigns n))
        (List.replicate n true ++ List.replicate n false) := by
      have := isPath_crossingSlabs (gatherLegs n) hlen
      rwa [permuteBy_gatherLegs_pairSigns] at this
    have r : IsPath (false :: List.replicate n true)
        (crossingSlabs (sweepLeg n) (false :: List.replicate n true))
        (List.replicate n true ++ [false]) := by
      have := isPath_crossingSlabs (sweepLeg n) (M := false :: List.replicate n true)
        fun c hc => by simpa using lt_of_mem_sweepLeg hc
      rwa [permuteBy_sweepLeg] at this
    have hs := (crossingSlabs_append_right (List.replicate n false) (sweepLeg n)
      (false :: List.replicate n true) fun c hc => by simpa using lt_of_mem_sweepLeg hc).1
    have hb₂ := crossingSlabs_append_left [true] (sweepLeg n)
      (false :: List.replicate n true ++ List.replicate n false) fun c hc => by
        have := lt_of_mem_sweepLeg hc
        simp; omega
    have hb₁ := crossingSlabs_append_left [true, false] (gatherLegs n) (pairSigns n) hlen
    have hp : permuteBy (shiftBy 2 (gatherLegs n)) (pairSigns (n + 1)) =
        true :: false :: (List.replicate n true ++ List.replicate n false) := by
      rw [Nat.add_comm n 1, pairSigns_add]
      exact (permuteBy_shiftBy (gatherLegs n) [true, false] (pairSigns n)).trans
        (congrArg ([true, false] ++ ·) (permuteBy_gatherLegs_pairSigns n))
    have hw : crossingSlabs (shiftBy 2 (gatherLegs n) ++ shiftBy 1 (sweepLeg n))
        (pairSigns (n + 1)) =
      (crossingSlabs (gatherLegs n) (pairSigns n)).map (Slab.addLeft [true, false]) ++
        ((crossingSlabs (sweepLeg n) (false :: List.replicate n true)).map
          (Slab.addRight (List.replicate n false))).map (Slab.addLeft [true]) := by
      rw [crossingSlabs_append, hp, ← hs, ← hb₂, ← hb₁]
      congr 2
    have r' := (r.addRight (List.replicate n false)).addLeft [true]
    have pp : IsPath (pairSigns (n + 1))
        ((crossingSlabs (gatherLegs n) (pairSigns n)).map (Slab.addLeft [true, false]) ++
          ((crossingSlabs (sweepLeg n) (false :: List.replicate n true)).map
            (Slab.addRight (List.replicate n false))).map (Slab.addLeft [true]))
        (List.replicate (n + 1) true ++ List.replicate (n + 1) false) := by
      have := (q.addLeft [true, false]).append r'
      simpa [List.replicate_succ, pairSigns, List.append_assoc] using this
    refine (ofWord_crossingSlabs_of_wordProd (N := 2 * (n + 1))
      (l' := shiftBy 2 (gatherLegs n) ++ shiftBy 1 (sweepLeg n)) (length_pairSigns _)
      (fun c hc => lt_of_mem_gatherLegs hc) ?_ ?_ h (hw ▸ pp)).trans ?_
    · intro c hc
      rcases List.mem_append.1 hc with hc | hc <;>
        obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
      · have := lt_of_mem_gatherLegs hd
        show d.1 + 2 + 1 < _
        omega
      · have := lt_of_mem_sweepLeg hd
        show d.1 + 1 + 1 < _
        omega
    · rw [wordProd_append, wordProd_shiftBy, wordProd_shiftBy, wordProd_gatherLegs,
        wordProd_gatherLegs, wordProd_sweepLeg, Nat.add_comm n 1,
        gatherProd_add (σNat_rel _) 1 n (by omega)]
      simp [gatherProd, Garside.ascProd_zero, blockProd_succ_left, shift_shift]
    have c : IsPath (S := RibbonCat.sig)
        ([true] ++ ((List.replicate n true ++ [false]) ++ List.replicate n false)) []
        (List.replicate (n + 1) true ++ List.replicate (n + 1) false) := by
      show _ = _
      simp [List.replicate_succ]
    have qr := (q.addLeft [true, false]).append r'
    refine (ofWord_congr (hw.trans (List.append_nil _).symm) _ (qr.append c)).trans ?_
    refine (ofWord_append qr c).trans ?_
    rw [ofWord_append (q.addLeft [true, false]) r', ofWord_map_addLeft [true, false] q,
      ofWord_map_addLeft [true] (r.addRight _), ofWord_map_addRight _ r, ofWord_gatherLegs n q,
      ofWord_sweepLeg false true n r]
    refine Eq.trans ?_ (gather_step (t := pt true) (f := pt false) (arcsIso n)
      (gatherIso (pt true) (pt false) n) (strandsIso true n) (strandsIso false n))
    have hc : (ofWord [] c : _) = (show pt true ⊗ ((ofList (List.replicate n true) ⊗ pt false) ⊗
          ofList (List.replicate n false)) ⟶
        (pt true ⊗ ofList (List.replicate n true)) ⊗ (pt false ⊗ ofList (List.replicate n false))
        from pt true ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv) := rfl
    have hu : (α_ (pt true) (pt false) (ofList (List.replicate n true) ⊗
          ofList (List.replicate n false))).hom ≫ pt true ◁ (α_ (pt false)
            (ofList (List.replicate n true)) (ofList (List.replicate n false))).inv =
        𝟙 (ofList ([true, false] ++ (List.replicate n true ++ List.replicate n false))) := rfl
    rw [hc, hu]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.id_comp _).symm)

/-- The conjugations cancel. -/
theorem capArcs_eq {A A' S S' T T' : RibbonCat} (κ : 𝟙_ RibbonCat ⟶ A) (I : A ≅ A')
    (G : A ≅ S ⊗ T) (σ : S ≅ S') (τ : T ≅ T') (u : S' ⟶ S') (χ : A' ⟶ A') :
    ((κ ≫ I.hom) ≫ ((I.inv ≫ G.hom ≫ (σ.hom ⊗ₘ τ.hom)) ≫ u ▷ T') ≫
        ((σ.inv ⊗ₘ τ.inv) ≫ G.inv ≫ I.hom)) ≫ χ =
      (κ ≫ (λ_ A).inv ≫ (𝟙_ RibbonCat ◁ G.hom ≫ (α_ _ _ _).inv ≫
        (𝟙_ RibbonCat ◁ (σ.hom ≫ u ≫ σ.inv)) ▷ T ≫ (α_ _ _ _).hom ≫
          𝟙_ RibbonCat ◁ G.inv) ≫ (λ_ A).hom ≫ I.hom ≫ χ ≫ I.inv) ≫ I.hom := by
  have hu : (σ.hom ⊗ₘ τ.hom) ≫ u ▷ T' ≫ (σ.inv ⊗ₘ τ.inv) = (σ.hom ≫ u ≫ σ.inv) ▷ T := by
    rw [← tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, Iso.hom_inv_id, tensorHom_id]
  calc _ = κ ≫ G.hom ≫ ((σ.hom ⊗ₘ τ.hom) ≫ u ▷ T' ≫ (σ.inv ⊗ₘ τ.inv)) ≫ G.inv ≫ I.hom ≫ χ := by
        simp
    _ = _ := by rw [hu]; simp

/-- **The word of a slot cap with its clasps**: arcs with the braid on their first legs, each
clasped. -/
theorem ofWord_capWord_claspSlabs {m : ℕ} {v : List (Fin (m - 1) × Bool)}
    (hv : BraidGroup.mk m (FreeGroup.mk v) ∈ PureBraidGroup m)
    (h : IsPath [] (cupSlabs m ++ crossingSlabs (capWord v) (pairSigns m) ++ claspSlabs m)
      (pairSigns m)) :
    ofWord _ h = (cupsMany (cup true) m ≫ (λ_ _).inv ≫
        legsMap (pt true) (pt false) m
          (𝟙_ RibbonCat ◁ wordMap (positions v) (List.replicate m (pt true))) ≫
        (λ_ _).hom ≫ claspMany (cup true) (cap' true) m) ≫ (arcsIso m).hom := by
  let P : List Bool := List.replicate m true
  let R : List Bool := List.replicate m false
  have hN : permuteBy (gatherLegs m) (pairSigns m) = P ++ R := permuteBy_gatherLegs_pairSigns m
  have hlen : ∀ c ∈ gatherLegs m, c.1 + 1 < (pairSigns m).length := fun c hc => by
    rw [length_pairSigns]; exact lt_of_mem_gatherLegs hc
  have hundo : ∀ c ∈ undoCrossings (gatherLegs m), c.1 + 1 < 2 * m := fun c hc => by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    exact lt_of_mem_gatherLegs (c := d) (List.mem_reverse.1 hd)
  have pG : IsPath (pairSigns m) (crossingSlabs (gatherLegs m) (pairSigns m)) (P ++ R) := by
    have := isPath_crossingSlabs (gatherLegs m) hlen
    rwa [hN] at this
  have pU : IsPath (P ++ R) (crossingSlabs (undoCrossings (gatherLegs m)) (P ++ R))
      (pairSigns m) := by
    have h := isPath_crossingSlabs (undoCrossings (gatherLegs m)) (M := P ++ R) fun c hc => by
      simpa [P, R, two_mul] using hundo c hc
    rwa [← hN, permuteBy_undoCrossings, hN] at h
  have hmid := isPath_crossingSlabs_replicate true (positions v) (N := m) fun d hd =>
    lt_of_mem_positions hd
  obtain ⟨hr, hP⟩ := crossingSlabs_append_right R (positions v) P fun d hd => by
    simpa [P] using lt_of_mem_positions hd
  rw [show permuteBy (positions v) P = P from permuteBy_positions_of_mem hv (by simp [P])] at hP
  have pC := isPath_cupSlabs m
  have pV := hmid.addRight R
  have e : cupSlabs m ++ crossingSlabs (capWord v) (pairSigns m) ++ claspSlabs m =
      cupSlabs m ++ (crossingSlabs (gatherLegs m) (pairSigns m) ++
        (crossingSlabs (positions v) P).map (Slab.addRight R) ++
          crossingSlabs (undoCrossings (gatherLegs m)) (P ++ R)) ++ claspSlabs m := by
    rw [capWord, crossingSlabs_append, crossingSlabs_append, permuteBy_append, hN, hr, hP]
  have hU : ofWord _ pU = (show ofList P ⊗ ofList R ⟶ ofList (pairSigns m) from
      ((strandsIso true m).inv ⊗ₘ (strandsIso false m).inv) ≫
        (gatherIso (pt true) (pt false) m).inv ≫ (arcsIso m).hom) := by
    have key : ofWord _ pG ≫ ofWord _ pU = 𝟙 _ := by
      have hall : ∀ c ∈ gatherLegs m ++ undoCrossings (gatherLegs m), c.1 + 1 < 2 * m :=
        fun c hc => (List.mem_append.1 hc).elim lt_of_mem_gatherLegs (hundo c)
      have he : crossingSlabs (gatherLegs m ++ undoCrossings (gatherLegs m)) (pairSigns m) =
          crossingSlabs (gatherLegs m) (pairSigns m) ++
            crossingSlabs (undoCrossings (gatherLegs m)) (P ++ R) := by
        rw [crossingSlabs_append, hN]
      rw [← ofWord_append pG pU, ofWord_congr he.symm _ (he ▸ pG.append pU)]
      refine (ofWord_crossingSlabs_of_wordProd (N := 2 * m) (l' := []) (length_pairSigns m) hall
        (by simp) ?_ _ rfl).trans (ofWord_nil _)
      rw [wordProd_append, wordProd_undoCrossings, inv_mul_cancel]
      rfl
    rw [ofWord_gatherLegs m pG] at key
    let J : ofList (pairSigns m) ≅ ofList P ⊗ ofList R := (arcsIso m).symm ≪≫
      gatherIso (pt true) (pt false) m ≪≫ tensorIso (strandsIso true m) (strandsIso false m)
    refine ((Iso.hom_comp_eq_id J).1 key).trans ?_
    exact Category.assoc _ _ _
  refine (ofWord_congr e h ((pC.append ((pG.append pV).append pU)).append
    (isPath_claspSlabs m))).trans ?_
  rw [ofWord_append (pC.append ((pG.append pV).append pU)) (isPath_claspSlabs m),
    ofWord_append pC ((pG.append pV).append pU), ofWord_append (pG.append pV) pU,
    ofWord_append pG pV, ofWord_map_addRight R hmid pV, ofWord_gatherLegs m pG, hU,
    ofWord_cupSlabs m pC, ofWord_claspSlabs m, legsMap_eq, claspMany_eq_claspLine]
  have hmap : wordMap (positions v) (List.replicate m (pt true)) =
      (strandsIso true m).hom ≫ ofWord _ hmid ≫ (strandsIso true m).inv :=
    wordMap_eq (crossTo_replicate true (positions v) fun d hd => lt_of_mem_positions hd)
  rw [hmap]
  exact capArcs_eq (cupsMany (cup true) m) (arcsIso m) (gatherIso (pt true) (pt false) m)
    (strandsIso true m) (strandsIso false m) (ofWord _ hmid) (claspLine m)

end FiniteTypeFoundations

end

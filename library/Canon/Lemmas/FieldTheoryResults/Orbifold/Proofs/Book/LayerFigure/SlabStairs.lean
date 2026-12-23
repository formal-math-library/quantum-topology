/-
Staircases of crossings between the rows of a front picture.
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.GermPatterns
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.WordCrossing

/-!
# Staircases in front pictures

Between rows of a front picture in which a line stands past one letter fewer at each, the slab
values compose to the staircase of the crossings.  The slabs of a crossing and of a coupon of two
letters are morphisms of a pair on their block, so both serve as its steps.

## Main results

* `FieldTheoryResults.Orbifold.crossSlab_eq_blockOp`, `FieldTheoryResults.Orbifold.couponSlab_eq_blockOp`: the steps.
* `FieldTheoryResults.Orbifold.hasSlabValue_stairs`, `FieldTheoryResults.Orbifold.hasSlabValue_stairsBar`: the two
  staircases.
-/

open CategoryTheory MonoidalCategory Autonomous RibbonGraphB RibbonGraphB.Diagram
open TangleB.RibbonCat (signedObj)
open DefectTQFT.SurgeryHQFT (crossSlab couponSlab)

universe z v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V]

/-- A crossing of neighbours is the crossing of the pair on its block. -/
theorem crossSlab_eq_blockOp (l : List (V × Bool)) (p : Bool) (y t : V × Bool)
    (r : List (V × Bool)) :
    crossSlab l p y t r =
      blockOp signedObj l (pairOp signedObj (crossMap p (signedObj y) (signedObj t))) r := by
  refine congrArg (listWhiskerLeft signedObj l) ?_
  change passMap signedObj p y [t] r =
    blockOp signedObj [] (a := [y, t]) (b := [t, y]) (pairOp signedObj _) r
  rw [blockOp_pairOp]
  dsimp [passMap, Autonomous.listObj]
  rw [crossMap_tensor_right, crossMap_unit_right]
  simp
  monoidal

variable [Preadditive V]

omit [Preadditive V] [BraidedCategory V] in
/-- A coupon of two letters on two is a morphism of the pair on its block. -/
theorem couponSlab_eq_blockOp (l : List (V × Bool)) (x y x' y' : V × Bool) (r : List (V × Bool))
    (g : signedObj x ⊗ signedObj y ⟶ signedObj x' ⊗ signedObj y') :
    couponSlab l [x, y] [x', y'] r g = blockOp signedObj l (pairOp signedObj g) r := by
  refine congrArg (listWhiskerLeft signedObj l) ?_
  congr 2
  simp only [pairOp, tensorListIso, tensorListCons, Autonomous.listObj, List.map,
    RibbonGraphB.tensorList]
  simp

variable [MonoidalPreadditive V] {θ : 𝟭 V ≅ 𝟭 V} {hθ : TensorCat.IsRibbon θ} {ι : Type z}
  {a : ι → V × Bool} {t : V × Bool} {A B : Boundary V} {D : Diagram A B} {W : Finset (ℝ × ℝ)}
  {L : Set ℝ}

/-- **A staircase in a front picture**: the row `R k` has the line past all but the first `k`
letters of the word and stands above the row `R (k + 1)`, and every slab between two is a crossing
of the line with one letter. -/
theorem hasSlabValue_stairs (c : ∀ i, signedObj (a i) ⊗ signedObj t ⟶ signedObj t ⊗ signedObj (a i))
    (post : List (V × Bool)) (hL : L ⊆ Set.Ioo 0 1) : ∀ (l : List ι) (_ : l ≠ [])
    (pre : List (V × Bool)) {R : ℕ → D.Row},
    (R l.length).height ∈ insert 0 L → (R 0).height ∈ insert 1 L →
    (∀ k, 0 < k → k < l.length → (R k).height ∈ L) →
    (∀ k < l.length, (R (k + 1)).height < (R k).height) →
    (∀ k (hk : k < l.length),
      ∃ (e : (R (k + 1)).word =
          (pre ++ (l.take k).map a) ++ ([a l[k], t] ++ ((l.drop (k + 1)).map a ++ post)))
        (e' : (pre ++ (l.take k).map a) ++ ([t, a l[k]] ++ ((l.drop (k + 1)).map a ++ post)) =
          (R k).word),
        HasSlabValue hθ D W L (R (k + 1)) (R k) ((castIso signedObj e).hom ≫
          blockOp signedObj (pre ++ (l.take k).map a) (pairOp signedObj (c l[k]))
            ((l.drop (k + 1)).map a ++ post) ≫ (castIso signedObj e').hom)) →
    ∀ (e : (R l.length).word = pre ++ ((l.map a ++ [t]) ++ post))
      (e' : pre ++ ((t :: l.map a) ++ post) = (R 0).word),
      HasSlabValue hθ D W L (R l.length) (R 0) ((castIso signedObj e).hom ≫
        blockOp signedObj pre (wordCrossing signedObj a t c l) post ≫
          (castIso signedObj e').hom)
  | [], h, _, _, _, _, _, _, _ => absurd rfl h
  | [i], _, pre, R, _, _, _, _, hv => fun e e' => by
    obtain ⟨f, f', hf⟩ := hv 0 zero_lt_one
    refine (?_ : _ = (castIso signedObj e).hom ≫
      blockOp signedObj pre (wordCrossing signedObj a t c [i]) post ≫
        (castIso signedObj e').hom) ▸ hf
    rw [blockOp_wordCrossing_singleton]
    simp only [Category.assoc, castIso_hom_trans, castIso_hom_trans_assoc]
    exact castIso_blockOp_congr signedObj _ (List.append_nil pre) (List.nil_append post) _ _ _ _
  | i :: j :: l, _, pre, R, hn, h0, hmid, hlt, hv => fun e e' => by
    have hlen : 0 < (i :: j :: l).length := Nat.succ_pos _
    obtain ⟨f, f', hf⟩ := hv 0 hlen
    have e₁ : (R 1).word = (pre ++ [a i]) ++ ((t :: (j :: l).map a) ++ post) := by
      simpa [List.append_assoc] using f
    have eₙ : (R (j :: l).length.succ).word =
        (pre ++ [a i]) ++ (((j :: l).map a ++ [t]) ++ post) := by
      simpa [List.append_assoc] using e
    have hrest := hasSlabValue_stairs c post hL (j :: l) (List.cons_ne_nil j l) (pre ++ [a i])
      (R := fun k => R (k + 1)) hn (Set.mem_insert_of_mem _ (hmid 1 zero_lt_one (by simp)))
      (fun k hk hk' => hmid (k + 1) (Nat.succ_pos k) (Nat.succ_lt_succ hk'))
      (fun k hk => hlt _ (Nat.succ_lt_succ hk))
      (fun k hk => by
        obtain ⟨g, g', hg⟩ := hv (k + 1) (Nat.succ_lt_succ hk)
        refine ⟨by simpa [List.append_assoc] using g, by simpa [List.append_assoc] using g', ?_⟩
        refine (?_ : _ = (castIso signedObj _).hom ≫ blockOp signedObj
          (pre ++ [a i] ++ ((j :: l).take k).map a) (pairOp signedObj (c (j :: l)[k]))
            (((j :: l).drop (k + 1)).map a ++ post) ≫ (castIso signedObj _).hom) ▸ hg
        exact castIso_blockOp_congr signedObj (pairOp signedObj (c (j :: l)[k]))
          (show pre ++ ((i :: j :: l).take (k + 1)).map a =
            pre ++ [a i] ++ ((j :: l).take k).map a by simp) rfl _ _ _ _)
      eₙ e₁.symm
    have hdown : ∀ k, 1 ≤ k → k ≤ (j :: l).length → (R (k + 1)).height < (R 1).height :=
      fun k h => by
        induction k, h using Nat.le_induction with
        | base => exact fun _ => hlt 1 (by simp)
        | succ k _ ih => exact fun hk => (hlt (k + 1) (by simpa using hk)).trans (ih (by omega))
    have h := hrest.trans hf (hmid 1 zero_lt_one (by simp)) hn h0 hL
      (hdown (j :: l).length (by simp) le_rfl) (hlt 0 hlen)
    refine (?_ : _ = (castIso signedObj e).hom ≫
      blockOp signedObj pre (wordCrossing signedObj a t c (i :: j :: l)) post ≫
        (castIso signedObj e').hom) ▸ h
    conv_rhs => rw [blockOp_wordCrossing_cons]
    simp only [Category.assoc, castIso_hom_trans, castIso_hom_trans_assoc]
    congr 2
    exact castIso_blockOp_congr signedObj (pairOp signedObj (c i)) (List.append_nil pre) rfl _ _ _ _

/-- **A staircase back in a front picture**: the row `R k` has the line past the first `k`
letters of the word and stands below the row `R (k + 1)`. -/
theorem hasSlabValue_stairsBar
    (c : ∀ i, signedObj t ⊗ signedObj (a i) ⟶ signedObj (a i) ⊗ signedObj t)
    (post : List (V × Bool)) (hL : L ⊆ Set.Ioo 0 1) : ∀ (l : List ι) (_ : l ≠ [])
    (pre : List (V × Bool)) {R : ℕ → D.Row},
    (R 0).height ∈ insert 0 L → (R l.length).height ∈ insert 1 L →
    (∀ k, 0 < k → k < l.length → (R k).height ∈ L) →
    (∀ k < l.length, (R k).height < (R (k + 1)).height) →
    (∀ k (hk : k < l.length),
      ∃ (e : (R k).word =
          (pre ++ (l.take k).map a) ++ ([t, a l[k]] ++ ((l.drop (k + 1)).map a ++ post)))
        (e' : (pre ++ (l.take k).map a) ++ ([a l[k], t] ++ ((l.drop (k + 1)).map a ++ post)) =
          (R (k + 1)).word),
        HasSlabValue hθ D W L (R k) (R (k + 1)) ((castIso signedObj e).hom ≫
          blockOp signedObj (pre ++ (l.take k).map a) (pairOp signedObj (c l[k]))
            ((l.drop (k + 1)).map a ++ post) ≫ (castIso signedObj e').hom)) →
    ∀ (e : (R 0).word = pre ++ ((t :: l.map a) ++ post))
      (e' : pre ++ ((l.map a ++ [t]) ++ post) = (R l.length).word),
      HasSlabValue hθ D W L (R 0) (R l.length) ((castIso signedObj e).hom ≫
        blockOp signedObj pre (wordCrossingBar signedObj a t c l) post ≫
          (castIso signedObj e').hom)
  | [], h, _, _, _, _, _, _, _ => absurd rfl h
  | [i], _, pre, R, _, _, _, _, hv => fun e e' => by
    obtain ⟨f, f', hf⟩ := hv 0 zero_lt_one
    refine (?_ : _ = (castIso signedObj e).hom ≫
      blockOp signedObj pre (wordCrossingBar signedObj a t c [i]) post ≫
        (castIso signedObj e').hom) ▸ hf
    rw [blockOp_wordCrossingBar_singleton]
    simp only [Category.assoc, castIso_hom_trans, castIso_hom_trans_assoc]
    exact castIso_blockOp_congr signedObj _ (List.append_nil pre) (List.nil_append post) _ _ _ _
  | i :: j :: l, _, pre, R, h0, hn, hmid, hlt, hv => fun e e' => by
    have hlen : 0 < (i :: j :: l).length := Nat.succ_pos _
    obtain ⟨f, f', hf⟩ := hv 0 hlen
    have e₁ : (R 1).word = (pre ++ [a i]) ++ ((t :: (j :: l).map a) ++ post) := by
      simpa [List.append_assoc] using f'.symm
    have eₙ : (pre ++ [a i]) ++ (((j :: l).map a ++ [t]) ++ post) =
        (R (j :: l).length.succ).word := by
      simpa [List.append_assoc] using e'
    have hrest := hasSlabValue_stairsBar c post hL (j :: l) (List.cons_ne_nil j l) (pre ++ [a i])
      (R := fun k => R (k + 1)) (Set.mem_insert_of_mem _ (hmid 1 zero_lt_one (by simp))) hn
      (fun k hk hk' => hmid (k + 1) (Nat.succ_pos k) (Nat.succ_lt_succ hk'))
      (fun k hk => hlt _ (Nat.succ_lt_succ hk))
      (fun k hk => by
        obtain ⟨g, g', hg⟩ := hv (k + 1) (Nat.succ_lt_succ hk)
        refine ⟨by simpa [List.append_assoc] using g, by simpa [List.append_assoc] using g', ?_⟩
        refine (?_ : _ = (castIso signedObj _).hom ≫ blockOp signedObj
          (pre ++ [a i] ++ ((j :: l).take k).map a) (pairOp signedObj (c (j :: l)[k]))
            (((j :: l).drop (k + 1)).map a ++ post) ≫ (castIso signedObj _).hom) ▸ hg
        exact castIso_blockOp_congr signedObj (pairOp signedObj (c (j :: l)[k]))
          (show pre ++ ((i :: j :: l).take (k + 1)).map a =
            pre ++ [a i] ++ ((j :: l).take k).map a by simp) rfl _ _ _ _)
      e₁ eₙ
    have hup : ∀ k, 1 ≤ k → k ≤ (j :: l).length → (R 1).height < (R (k + 1)).height :=
      fun k h => by
        induction k, h using Nat.le_induction with
        | base => exact fun _ => hlt 1 (by simp)
        | succ k _ ih => exact fun hk => (ih (by omega)).trans (hlt (k + 1) (by simpa using hk))
    have h := hf.trans hrest (hmid 1 zero_lt_one (by simp)) h0 hn hL (hlt 0 hlen)
      (hup (j :: l).length (by simp) le_rfl)
    refine (?_ : _ = (castIso signedObj e).hom ≫
      blockOp signedObj pre (wordCrossingBar signedObj a t c (i :: j :: l)) post ≫
        (castIso signedObj e').hom) ▸ h
    conv_rhs => rw [blockOp_wordCrossingBar_cons]
    simp only [Category.assoc, castIso_hom_trans, castIso_hom_trans_assoc]
    simp only [← Category.assoc]
    congr 2
    simp only [Category.assoc]
    exact castIso_blockOp_congr signedObj (pairOp signedObj (c i)) (List.append_nil pre) rfl _ _ _ _

end FieldTheoryResults.Orbifold

end

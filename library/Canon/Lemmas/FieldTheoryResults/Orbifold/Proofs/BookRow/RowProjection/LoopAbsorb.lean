/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.RegionAverage
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BendCoaction
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.DualMates
import Canon.Lemmas.Center.Mate

/-!
# What two loops of opposite sheets absorb

An endomorphism that the crossings onto the two sheets, one after the other, absorb is absorbed
by two nested loops of these sheets.  The gluings of a pipe, of segments and of the products of
pipes in `C_A` are of this kind, so two loops round a block of segments absorb the projection to
its product followed by the inclusion.

## Main definitions

* `FieldTheoryResults.Orbifold.IsDblAbsorbed`: absorbed by two crossings, one after the other.

## Main results

* `FieldTheoryResults.Orbifold.IsDblAbsorbed.comp_loop_loop`: absorbed by two nested loops.
* `FieldTheoryResults.Orbifold.isDblAbsorbed_segment`, `isDblAbsorbed_row`,
  `isDblAbsorbed_segments`: the gluings of segments.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT Pivotal
  DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {T X Y Z : C}

/-- An endomorphism that two crossings, one after the other, absorb. -/
def IsDblAbsorbed (a b : X ⊗ T ⟶ T ⊗ X) (q : X ⟶ X) : Prop :=
  q ▷ (T ⊗ T) ≫ dblCross a b = dblCross a b

variable {a b : X ⊗ T ⟶ T ⊗ X} {c d : Y ⊗ T ⟶ T ⊗ Y} {q : X ⟶ X}

/-- The identity is absorbed. -/
theorem isDblAbsorbed_id : IsDblAbsorbed a b (𝟙 X) := by simp [IsDblAbsorbed]

/-- What the first crossing absorbs is absorbed. -/
theorem isDblAbsorbed_of_fst (h : q ▷ T ≫ a = a) : IsDblAbsorbed a b q := by
  rw [IsDblAbsorbed, whiskerRight_dblCross, h]

/-- What passes the first crossing and is absorbed by the second is absorbed. -/
theorem isDblAbsorbed_of_snd (h₁ : q ▷ T ≫ a = a ≫ T ◁ q) (h₂ : q ▷ T ≫ b = b) :
    IsDblAbsorbed a b q := by
  rw [IsDblAbsorbed, whiskerRight_dblCross, h₁, dblCross_mid, h₂]

/-- Composites of absorbed maps are absorbed. -/
theorem IsDblAbsorbed.comp {q' : X ⟶ X} (h : IsDblAbsorbed a b q) (h' : IsDblAbsorbed a b q') :
    IsDblAbsorbed a b (q ≫ q') := by
  unfold IsDblAbsorbed at *
  rw [comp_whiskerRight_assoc, h', h]

/-- A map that carries the crossings carries the double crossing. -/
theorem whiskerRight_dblCross_natural {v : Z ⟶ X} {a' b' : Z ⊗ T ⟶ T ⊗ Z}
    (ha : v ▷ T ≫ a = a' ≫ T ◁ v) (hb : v ▷ T ≫ b = b' ≫ T ◁ v) :
    v ▷ (T ⊗ T) ≫ dblCross a b = dblCross a' b' ≫ (T ⊗ T) ◁ v := by
  simp only [dblCross, Category.assoc]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, ha, comp_whiskerRight]
  simp only [Category.assoc]
  rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hb,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  simp

/-- **A retraction up to absorbed maps transports absorbed maps**: `u` followed by a map `v`
that carries the crossings. -/
theorem IsDblAbsorbed.conj {u : X ⟶ Z} {v : Z ⟶ X} {a' b' : Z ⊗ T ⟶ T ⊗ Z} {g : Z ⟶ Z}
    (h : IsDblAbsorbed a b (u ≫ v)) (hg : IsDblAbsorbed a' b' g)
    (ha : v ▷ T ≫ a = a' ≫ T ◁ v) (hb : v ▷ T ≫ b = b' ≫ T ◁ v) :
    IsDblAbsorbed a b (u ≫ g ≫ v) := by
  unfold IsDblAbsorbed at *
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    whiskerRight_dblCross_natural ha hb, reassoc_of% hg, ← whiskerRight_dblCross_natural ha hb,
    ← comp_whiskerRight_assoc, h]

/-- Products of absorbed maps are absorbed by the crossings of the pair. -/
theorem IsDblAbsorbed.tensor {q' : Y ⟶ Y} (h : IsDblAbsorbed a b q)
    (h' : IsDblAbsorbed c d q') :
    IsDblAbsorbed (crossPair a c) (crossPair b d) (q ⊗ₘ q') := by
  unfold IsDblAbsorbed at *
  rw [dblCross_crossPair, MonoidalCategory.tensorHom_def', comp_whiskerRight, Category.assoc,
    whiskerRight_fst_crossPair, h]
  change (X ◁ q') ▷ (T ⊗ T) ≫ crossPair (dblCross a b) (dblCross c d) = _
  rw [whiskerRight_snd_crossPair, h']

/-- Absorbed by a pair on the left. -/
theorem IsDblAbsorbed.whiskerRight (h : IsDblAbsorbed a b q) :
    IsDblAbsorbed (crossPair a c) (crossPair b d) (q ▷ Y) := by
  simpa using h.tensor (isDblAbsorbed_id (a := c) (b := d))

/-- Absorbed by a pair on the right. -/
theorem IsDblAbsorbed.whiskerLeft {q' : Y ⟶ Y} (h : IsDblAbsorbed c d q') :
    IsDblAbsorbed (crossPair a c) (crossPair b d) (X ◁ q') := by
  simpa using (isDblAbsorbed_id (a := a) (b := b)).tensor h

/-- A map of the last two of four nested strands that the crossings of these two absorb is
absorbed. -/
theorem onTail_absorb {A I U₁ U₂ : C} (p : A ⊗ T ⟶ T ⊗ A) (i : I ⊗ T ⟶ T ⊗ I)
    {x₁ : U₁ ⊗ T ⟶ T ⊗ U₁} {x₂ : U₂ ⊗ T ⟶ T ⊗ U₂} {h : U₁ ⊗ U₂ ⟶ U₁ ⊗ U₂}
    (e : h ▷ T ≫ crossPair x₁ x₂ = crossPair x₁ x₂) :
    onTail A I h ▷ T ≫ crossPair (crossPair p (crossPair i x₁)) x₂ =
      crossPair (crossPair p (crossPair i x₁)) x₂ := by
  have pb : ∀ {U V W : C} (p : U ⊗ T ⟶ T ⊗ U) (q : V ⊗ T ⟶ T ⊗ V) (r : W ⊗ T ⟶ T ⊗ W),
      (α_ U V W).inv ▷ T ≫ crossPair (crossPair p q) r =
        crossPair p (crossPair q r) ≫ T ◁ (α_ U V W).inv := fun p q r => by
    rw [← cancel_epi ((α_ _ _ _).hom ▷ T), ← reassoc_of% crossPair_assoc p q r,
      ← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp]
    simp
  have m : ((α_ I U₁ U₂).hom ≫ I ◁ h ≫ (α_ I U₁ U₂).inv) ▷ T ≫ crossPair (crossPair i x₁) x₂ =
      crossPair (crossPair i x₁) x₂ := by
    simp only [comp_whiskerRight, Category.assoc]
    rw [pb, reassoc_of% whiskerRight_snd_crossPair, e, ← pb, ← comp_whiskerRight_assoc]
    simp
  simp only [onTail, comp_whiskerRight, Category.assoc]
  rw [pb, reassoc_of% whiskerRight_snd_crossPair]
  rw [m, ← pb, ← comp_whiskerRight_assoc]
  simp

/-- Two nested loops absorb what the two crossings absorb. -/
theorem IsDblAbsorbed.comp_loop_loop [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    {W W' W'' : C} (h : IsDblAbsorbed a b q) (w : T ⟶ T) (f : X ⟶ W)
    (b₁ : T ⊗ W ⟶ W' ⊗ T) (b₀ : T ⊗ W' ⟶ W'' ⊗ T) :
    q ≫ loop θ (X ◁ w ≫ a ≫ T ◁ loop θ (X ◁ w ≫ b ≫ T ◁ f ≫ b₁) ≫ b₀) =
      loop θ (X ◁ w ≫ a ≫ T ◁ loop θ (X ◁ w ≫ b ≫ T ◁ f ≫ b₁) ≫ b₀) := by
  let G := X ◁ w ≫ b ≫ T ◁ f ≫ b₁
  let H := (α_ T X T).hom ≫ T ◁ G ≫ (α_ T W' T).inv
  have hin : q ▷ T ≫ a ≫ T ◁ loop θ G = a ≫ T ◁ loop θ G := by
    rw [← loop_whiskerLeft, ← loop_whiskerRight_comp, ← loop_whiskerRight_comp]
    congr 1
    have e : ∀ (u : X ⊗ T ⟶ T ⊗ X), u ▷ T ≫ (α_ T X T).hom ≫ T ◁ G ≫ (α_ T W' T).inv =
        (X ⊗ T) ◁ w ≫ (α_ X T T).hom ≫ dblCross u b ≫ (α_ T T X).hom ≫
          T ◁ (T ◁ f ≫ b₁) ≫ (α_ T W' T).inv := fun u => by
      simp only [G, dblCross]
      calc
        _ = 𝟙 _ ⊗≫ (u ▷ T ≫ (T ⊗ X) ◁ w) ⊗≫ T ◁ (b ≫ T ◁ f ≫ b₁) ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by rw [← whisker_exchange]; monoidal
    rw [e, ← whisker_exchange_assoc, associator_naturality_left_assoc,
      reassoc_of% h]
  rw [← loop_whiskerRight_comp, ← whisker_exchange_assoc]
  simp only [G] at hin
  rw [reassoc_of% hin]

end General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- The flips of a slot back and to are the contraction of the two dual lines on the second
sheet. -/
theorem dualFlip_vertexBar_vertex :
    dualFlip D D.vertexBar ≫ dualFlip D D.vertex =
      contraction (dualActLeft D.bimodule.actLeft) (dualActRight θ (D.actAt 1)) := by
  rw [dualFlip, dualFlip, ← rightMate_transpose', ← rightMate_transpose',
    ← CenterInduction.rightMate_comp, D.vertex_vertexBar]
  exact rightMate_contraction _ (dualActLeft_evaluation _) (by
    rw [← bendOutput_coRight D.isRibbon D.symmetric, bendOutput_evaluation])

variable [IsIdempotentComplete C] (S S₀ S₁ : C)

/-- **The gluing of a segment is absorbed.** -/
theorem isDblAbsorbed_segment : IsDblAbsorbed (segmentCross D S 0) (segmentCross D S 1)
    (segmentProj D S ≫ segmentIncl D S) := by
  have h := partSlide_pipe D S
  have pipe : IsDblAbsorbed (pipeCross D S 0) (pipeCross D S 1)
      (pipeProj D S ≫ pipeIncl D S) := by
    rw [pipeProj_incl]
    exact (isDblAbsorbed_of_fst h.fst.below).comp
      (isDblAbsorbed_of_snd h.commute_crossing.2 h.snd.below)
  have flips : IsDblAbsorbed (segmentCross D S 0) (segmentCross D S 1)
      (onTail D.T (D.T ⊗ S) (dualFlip D D.vertexBar) ≫
        onTail D.T (D.T ⊗ S) (dualFlip D D.vertex)) := by
    have e : onTail D.T (D.T ⊗ S) (dualFlip D D.vertexBar) ≫
        onTail D.T (D.T ⊗ S) (dualFlip D D.vertex) =
        onTail D.T (D.T ⊗ S) (dualFlip D D.vertexBar ≫ dualFlip D D.vertex) := by
      simp [onTail]
    rw [e, dualFlip_vertexBar_vertex]
    refine isDblAbsorbed_of_fst ?_
    exact onTail_absorb _ _ (contraction_whiskerRight_crossPair
      (isCrossing_dualLine D 1).below_comp (isCrossing_dualLine D 1).left)
  have key := flips.conj pipe (segment_flip_cross D S 0) (segment_flip_cross D S 1)
  exact ((Category.assoc ..).trans (congrArg (_ ≫ ·) (Category.assoc ..).symm) :
    segmentProj D S ≫ segmentIncl D S = _) ▸ key

/-- The gluing of two objects of `C_A` is absorbed by their crossings. -/
theorem isDblAbsorbed_pair (X Y : D.CrossingObject) :
    IsDblAbsorbed (crossPair (X.sigma 0) (Y.sigma 0)) (crossPair (X.sigma 1) (Y.sigma 1))
      (pairProj X Y ≫ pairIncl X Y) := by
  rw [pairProj_incl]
  exact isDblAbsorbed_of_fst
    (contraction_whiskerRight_crossPair (X.below_sigma 0) (Y.isCrossing_sigma 0).left)

attribute [local instance] CrossingObject.monoidalCategory

/-- The gluing of objects of `C_A` at slots is absorbed by their crossings. -/
theorem isDblAbsorbed_slots : ∀ {n : ℕ} (P : Fin (n + 1) → D.CrossingObject),
    IsDblAbsorbed (slotsCrossing fun s => (P s).sigma 0) (slotsCrossing fun s => (P s).sigma 1)
      (slotsProj P ≫ slotsIncl P)
  | 0, P => by
    have e : slotsProj P ≫ slotsIncl P = 𝟙 _ := by
      have e' : (ρ_ (P 0)).inv.1 ≫ (ρ_ (P 0)).hom.1 = 𝟙 (P 0).X :=
        congrArg Subtype.val (ρ_ (P 0)).inv_hom_id
      rw [slotsProj_one]
      simp only [slotsIncl, Category.assoc]
      refine (congrArg ((ρ_ (P 0).X).hom ≫ ·) ((Category.assoc ..).symm.trans
        ((congrArg (· ≫ (ρ_ (P 0).X).inv) e').trans (Category.id_comp _)))).trans ?_
      exact Iso.hom_inv_id _
    rw [e]
    exact isDblAbsorbed_id
  | _ + 1, P => by
    have rest := (isDblAbsorbed_slots fun s => P s.succ).whiskerLeft
      (a := (P 0).sigma 0) (b := (P 0).sigma 1)
    rw [MonoidalCategory.whiskerLeft_comp] at rest
    have nat : ∀ i : Fin 2, ((P 0).X ◁ slotsIncl fun s => P s.succ) ▷ D.T ≫
        crossPair ((P 0).sigma i) (slotsCrossing fun s => (P s.succ).sigma i) =
        crossPair ((P 0).sigma i) ((slotsObj fun s => P s.succ).sigma i) ≫
          D.T ◁ ((P 0).X ◁ slotsIncl fun s => P s.succ) := fun i => by
      simpa using crossPair_natural (f := 𝟙 (P 0).X) (a := (P 0).sigma i) (a' := (P 0).sigma i)
        (by simp) (slotsIncl_sigma (fun s => P s.succ) i)
    have key := rest.conj (isDblAbsorbed_pair D (P 0) (slotsObj fun s => P s.succ)) (nat 0) (nat 1)
    rw [slotsProj_succ]
    simpa only [slotsIncl, slotsCrossing, Category.assoc] using key

omit [IsIdempotentComplete C] in
/-- Absorbed at each slot is absorbed at all slots. -/
theorem isDblAbsorbed_slotsMap : ∀ {n : ℕ} {M : Fin (n + 1) → C}
    {a b : ∀ s, M s ⊗ D.T ⟶ D.T ⊗ M s} {q : ∀ s, M s ⟶ M s},
    (∀ s, IsDblAbsorbed (a s) (b s) (q s)) →
      IsDblAbsorbed (slotsCrossing a) (slotsCrossing b) (slotsMap q)
  | 0, M, a, b, q, h => by
    have nat : ∀ c : M 0 ⊗ D.T ⟶ D.T ⊗ M 0, (ρ_ (M 0)).inv ▷ D.T ≫
        ((ρ_ (M 0)).hom ▷ D.T ≫ c ≫ D.T ◁ (ρ_ (M 0)).inv) = c ≫ D.T ◁ (ρ_ (M 0)).inv :=
      fun c => by rw [inv_hom_whiskerRight_assoc]
    have key := (isDblAbsorbed_id (a := slotsCrossing a) (b := slotsCrossing b)).comp
      (IsDblAbsorbed.conj (u := (ρ_ (M 0)).hom) (v := (ρ_ (M 0)).inv)
        (by rw [Iso.hom_inv_id]; exact isDblAbsorbed_id) (h 0) (nat (a 0)) (nat (b 0)))
    simpa [slotsCrossing, slotsMap] using key
  | _ + 1, _, _, _, _, h => (h 0).tensor (isDblAbsorbed_slotsMap fun s => h s.succ)

variable {m : ℕ} (sl : Fin (m + 1) → C)

/-- **The gluing of the segments of all slots is absorbed.** -/
theorem isDblAbsorbed_row :
    IsDblAbsorbed (slotsCrossing fun s => segmentCross D (sl s) 0)
      (slotsCrossing fun s => segmentCross D (sl s) 1) (rowProj sl ≫ rowIncl sl) := by
  have maps := isDblAbsorbed_slotsMap D fun s => isDblAbsorbed_segment D (sl s)
  rw [← slotsMap_comp] at maps
  have nat := fun i => slotsMap_crossing fun s => segmentIncl_sigma D (sl s) i
  simpa only [rowProj, rowIncl, Category.assoc] using
    maps.conj (isDblAbsorbed_slots D fun s => pipeObject D (sl s)) (nat 0) (nat 1)

omit [IsIdempotentComplete C] in
/-- A map of the middle strands of a region passes the crossings of its block. -/
theorem blockCross_natural {N N' : C} {c : Fin 2 → (N ⊗ D.T ⟶ D.T ⊗ N)}
    {d : Fin 2 → (N' ⊗ D.T ⟶ D.T ⊗ N')} {f : N' ⟶ N} (i : Fin 2)
    (hf : f ▷ D.T ≫ c i = d i ≫ D.T ◁ f) :
    regionEmbed D S₀ S₁ ((D.Tᘁ : C) ◁ f ▷ D.T) ▷ D.T ≫ blockCross D S₀ S₁ c i =
      blockCross D S₀ S₁ d i ≫ D.T ◁ regionEmbed D S₀ S₁ ((D.Tᘁ : C) ◁ f ▷ D.T) := by
  have right : ∀ {X X' R : C} {v : X' ⟶ X} {a : X ⊗ D.T ⟶ D.T ⊗ X} {a' : X' ⊗ D.T ⟶ D.T ⊗ X'}
      (r : R ⊗ D.T ⟶ D.T ⊗ R), v ▷ D.T ≫ a = a' ≫ D.T ◁ v →
      (v ▷ R) ▷ D.T ≫ crossPair a r = crossPair a' r ≫ D.T ◁ (v ▷ R) := fun r h => by
    simpa using crossPair_natural (g := 𝟙 _) (b := r) (b' := r) h (by simp)
  have left : ∀ {X X' L : C} {v : X' ⟶ X} {a : X ⊗ D.T ⟶ D.T ⊗ X} {a' : X' ⊗ D.T ⟶ D.T ⊗ X'}
      (l : L ⊗ D.T ⟶ D.T ⊗ L), v ▷ D.T ≫ a = a' ≫ D.T ◁ v →
      (L ◁ v) ▷ D.T ≫ crossPair l a = crossPair l a' ≫ D.T ◁ (L ◁ v) := fun l h => by
    simpa using crossPair_natural (f := 𝟙 _) (a := l) (a' := l) (by simp) h
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals exact left _ (right _ (right _ (right _ (right _ (left _ (right _ hf))))))

/-- The gluing of a block is absorbed. -/
theorem isDblAbsorbed_block (Y : D.CrossingObject) :
    IsDblAbsorbed (blockCross D S₀ S₁ Y.sigma 0) (blockCross D S₀ S₁ Y.sigma 1)
      (blockProj D S₀ S₁ Y ≫ blockIncl D S₀ S₁ Y) := by
  let s := blockShift D.T (D.Tᘁ : C) S₀ S₁ Y.X
  have hs : ∀ i, s.inv ▷ D.T ≫ blockCross D S₀ S₁ Y.sigma i =
      crossPair (segmentCross D S₀ i) (crossPair (Y.sigma i) (segmentCross D S₁ i)) ≫
        D.T ◁ s.inv := fun i => by
    rw [← cancel_epi (s.hom ▷ D.T), hom_inv_whiskerRight_assoc,
      reassoc_of% blockShift_segmentCross D S₀ S₁ Y i, whiskerLeft_hom_inv, Category.comp_id]
  have right : IsDblAbsorbed
      (crossPair (Y.sigma 0) (segmentCross D S₁ 0)) (crossPair (Y.sigma 1) (segmentCross D S₁ 1))
      ((Y.X ◁ segmentProj D S₁ ≫ pairProj _ _) ≫ pairIncl _ _ ≫ Y.X ◁ segmentIncl D S₁) := by
    have outer := (isDblAbsorbed_segment D S₁).whiskerLeft (a := Y.sigma 0) (b := Y.sigma 1)
    rw [MonoidalCategory.whiskerLeft_comp] at outer
    have nat : ∀ i : Fin 2, (Y.X ◁ segmentIncl D S₁) ▷ D.T ≫
        crossPair (Y.sigma i) (segmentCross D S₁ i) =
        crossPair (Y.sigma i) ((pipeObject D S₁).sigma i) ≫
          D.T ◁ (Y.X ◁ segmentIncl D S₁) := fun i => by
      simpa using crossPair_natural (f := 𝟙 Y.X) (a := Y.sigma i) (a' := Y.sigma i) (by simp)
        (segmentIncl_sigma D S₁ i)
    simpa only [Category.assoc] using
      outer.conj (isDblAbsorbed_pair D Y (pipeObject D S₁)) (nat 0) (nat 1)
  have all : IsDblAbsorbed
      (crossPair (segmentCross D S₀ 0) (crossPair (Y.sigma 0) (segmentCross D S₁ 0)))
      (crossPair (segmentCross D S₀ 1) (crossPair (Y.sigma 1) (segmentCross D S₁ 1)))
      ((segmentProj D S₀ ⊗ₘ (Y.X ◁ segmentProj D S₁ ≫ pairProj _ _)) ≫
        (pairProj _ _ ≫ pairIncl _ _) ≫
          (segmentIncl D S₀ ⊗ₘ (pairIncl _ _ ≫ Y.X ◁ segmentIncl D S₁))) := by
    have outer := (isDblAbsorbed_segment D S₀).tensor right
    rw [← MonoidalCategory.tensorHom_comp_tensorHom] at outer
    have tail : ∀ i, (pairIncl _ _ ≫ Y.X ◁ segmentIncl D S₁) ▷ D.T ≫
        crossPair (Y.sigma i) (segmentCross D S₁ i) =
        (pairObject Y (pipeObject D S₁)).sigma i ≫
          D.T ◁ (pairIncl _ _ ≫ Y.X ◁ segmentIncl D S₁) := fun i => by
      have n := crossPair_natural (f := 𝟙 Y.X) (a := Y.sigma i) (a' := Y.sigma i) (by simp)
        (segmentIncl_sigma D S₁ i)
      rw [id_tensorHom] at n
      simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [n, ← reassoc_of% pairIncl_sigma]
    exact outer.conj (isDblAbsorbed_pair D _ _)
      (crossPair_natural (segmentIncl_sigma D S₀ 0) (tail 0))
      (crossPair_natural (segmentIncl_sigma D S₀ 1) (tail 1))
  have key := IsDblAbsorbed.conj (u := s.hom) (v := s.inv)
    (by rw [Iso.hom_inv_id]; exact isDblAbsorbed_id) all (hs 0) (hs 1)
  simpa only [blockProj, blockIncl, s, Category.assoc] using key

/-- **The gluing of a block with all segments as strands is absorbed.** -/
theorem isDblAbsorbed_segments :
    IsDblAbsorbed (blockCross D S₀ S₁ (fun i => slotsCrossing fun s => segmentCross D (sl s) i) 0)
      (blockCross D S₀ S₁ (fun i => slotsCrossing fun s => segmentCross D (sl s) i) 1)
      (segmentsProj D S₀ S₁ sl ≫ segmentsIncl D S₀ S₁ sl) := by
  have row : IsDblAbsorbed
      (blockCross D S₀ S₁ (fun i => slotsCrossing fun s => segmentCross D (sl s) i) 0)
      (blockCross D S₀ S₁ (fun i => slotsCrossing fun s => segmentCross D (sl s) i) 1)
      (regionEmbed D S₀ S₁ ((D.Tᘁ : C) ◁ rowProj sl ▷ D.T) ≫
        regionEmbed D S₀ S₁ ((D.Tᘁ : C) ◁ rowIncl sl ▷ D.T)) := by
    rw [← regionEmbed_comp, ← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight]
    have h := isDblAbsorbed_row D sl
    simp only [blockCross, regionCross, Matrix.cons_val_zero, Matrix.cons_val_one, regionEmbed]
    exact (((((h.whiskerRight.whiskerLeft).whiskerRight).whiskerRight).whiskerRight
      ).whiskerRight).whiskerLeft
  have nat := fun i => blockCross_natural D S₀ S₁
    (d := (slotsObj fun s => pipeObject D (sl s)).sigma)
    (c := fun i => slotsCrossing fun s => segmentCross D (sl s) i) i (rowIncl_sigma sl i)
  simpa only [segmentsProj, segmentsIncl, Category.assoc] using
    row.conj (isDblAbsorbed_block D S₀ S₁ _) (nat 0) (nat 1)

end FieldTheoryResults.Orbifold

end

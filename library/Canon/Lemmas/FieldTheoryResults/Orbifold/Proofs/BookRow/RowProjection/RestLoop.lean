/-
A block of gaps and slots at rest inside a loop of a line.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.GapRest
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.RegionAverage

/-!
# The loop round a block at rest

At rest the block between two segments consists of gaps, each a line and a dual line, and the
strands of slots between them.  The flips of the gaps bring it to the strands of a region, and
they carry the loop of a line round a coupon on the block to the loop round the region.

## Main definitions

* `FieldTheoryResults.Orbifold.restBlock`, `blockFlip`: the block at rest and its flips.
* `FieldTheoryResults.Orbifold.restCross`, `restCrossBar`, `restLoop`: its crossings and the loop.

## Main results

* `FieldTheoryResults.Orbifold.blockFlip_cross`, `blockFlip_crossBar`: the flips pass a line.
* `FieldTheoryResults.Orbifold.blockFlip_regionLoop`: the flips carry the loop.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum

section Shift

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (T Q I N : C)

/-- The brackets after the first flip of a block. -/
def flipShift : (Q ⊗ T) ⊗ (I ⊗ (Q ⊗ (N ⊗ T))) ≅ Q ⊗ ((((T ⊗ I) ⊗ Q) ⊗ N) ⊗ T) :=
  ⊗𝟙

variable {T Q I N}

/-- The brackets pass a line. -/
theorem flipShift_cross (q : Q ⊗ T ⟶ T ⊗ Q) (v : T ⊗ T ⟶ T ⊗ T) (a : I ⊗ T ⟶ T ⊗ I)
    (c : N ⊗ T ⟶ T ⊗ N) :
    (flipShift T Q I N).hom ▷ T ≫
        crossPair q (crossPair (crossPair (crossPair (crossPair v a) q) c) v) =
      crossPair (crossPair q v) (crossPair a (crossPair q (crossPair c v))) ≫
        T ◁ (flipShift T Q I N).hom := by
  simp only [flipShift, crossPair]
  monoidal

/-- The brackets pass a line back. -/
theorem flipShift_crossBar (q : T ⊗ Q ⟶ Q ⊗ T) (v : T ⊗ T ⟶ T ⊗ T) (a : T ⊗ I ⟶ I ⊗ T)
    (c : T ⊗ N ⟶ N ⊗ T) :
    T ◁ (flipShift T Q I N).hom ≫
        crossPairBar q (crossPairBar (crossPairBar (crossPairBar (crossPairBar v a) q) c) v) =
      crossPairBar (crossPairBar q v) (crossPairBar a (crossPairBar q (crossPairBar c v))) ≫
        (flipShift T Q I N).hom ▷ T := by
  simp only [flipShift, crossPairBar]
  monoidal

/-- A line with nothing to cross. -/
theorem crossPair_unit (q : Q ⊗ T ⟶ T ⊗ Q) (v : T ⊗ T ⟶ T ⊗ T) :
    (Q ◁ (λ_ T).inv) ▷ T ≫ crossPair q (crossPair ((λ_ T).hom ≫ (ρ_ T).inv) v) =
      crossPair q v ≫ T ◁ (Q ◁ (λ_ T).inv) := by
  simp only [crossPair]
  monoidal

/-- A line back with nothing to cross. -/
theorem crossPairBar_unit (q : T ⊗ Q ⟶ Q ⊗ T) (v : T ⊗ T ⟶ T ⊗ T) :
    T ◁ (Q ◁ (λ_ T).inv) ≫ crossPairBar q (crossPairBar ((ρ_ T).hom ≫ (λ_ T).inv) v) =
      crossPairBar q v ≫ (Q ◁ (λ_ T).inv) ▷ T := by
  simp only [crossPairBar]
  monoidal

end Shift

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- The crossings of the strands of a slot at rest. -/
def slotRestCross (S : C) : Fin 2 → (innerPipe D S ⊗ D.T ⟶ D.T ⊗ innerPipe D S) :=
  ![crossPair (crossPair (β_ D.T D.T).inv (β_ D.T S).inv)
      (transpose D.T (D.Tᘁ : C) D.vertexBar),
    crossPair (crossPair D.vertexBar (β_ S D.T).hom) (β_ (D.Tᘁ : C) D.T).hom]

/-- The crossings back of the strands of a slot at rest. -/
def slotRestCrossBar (S : C) : Fin 2 → (D.T ⊗ innerPipe D S ⟶ innerPipe D S ⊗ D.T) :=
  ![crossPairBar (crossPairBar (β_ D.T D.T).hom (β_ D.T S).hom)
      (dualStrandBar D (D.sheetBimodule 1) D.vertex),
    crossPairBar (crossPairBar D.vertex (β_ S D.T).inv) (β_ (D.Tᘁ : C) D.T).inv]

/-- **A block at rest**: gaps with the strands of a slot between any two. -/
def restBlock : ∀ {n : ℕ}, (Fin n → C) → C
  | 0, _ => D.T ⊗ (D.Tᘁ : C)
  | _ + 1, S => (D.T ⊗ (D.Tᘁ : C)) ⊗ (innerPipe D (S 0) ⊗ restBlock fun s => S s.succ)

/-- The crossings of a block at rest. -/
def restCross : ∀ {n : ℕ} (S : Fin n → C),
    Fin 2 → (restBlock D S ⊗ D.T ⟶ D.T ⊗ restBlock D S)
  | 0, _, i => gapRestCross D i
  | _ + 1, S, i => crossPair (gapRestCross D i)
      (crossPair (slotRestCross D (S 0) i) (restCross (fun s => S s.succ) i))

/-- The crossings back of a block at rest. -/
def restCrossBar : ∀ {n : ℕ} (S : Fin n → C),
    Fin 2 → (D.T ⊗ restBlock D S ⟶ restBlock D S ⊗ D.T)
  | 0, _, i => gapRestCrossBar D i
  | _ + 1, S, i => crossPairBar (gapRestCrossBar D i)
      (crossPairBar (slotRestCrossBar D (S 0) i) (restCrossBar (fun s => S s.succ) i))

/-- The crossings of any number of segments. -/
def segmentsCross : ∀ {n : ℕ} (S : Fin n → C), Fin 2 →
    (slotsObj (fun s => pipeStrands D (S s)) ⊗ D.T ⟶ D.T ⊗ slotsObj fun s => pipeStrands D (S s))
  | 0, _, _ => (λ_ D.T).hom ≫ (ρ_ D.T).inv
  | _ + 1, S, i => crossPair (segmentCross D (S 0) i) (segmentsCross (fun s => S s.succ) i)

/-- The crossings back of any number of segments. -/
def segmentsCrossBar : ∀ {n : ℕ} (S : Fin n → C), Fin 2 →
    (D.T ⊗ slotsObj (fun s => pipeStrands D (S s)) ⟶ slotsObj (fun s => pipeStrands D (S s)) ⊗ D.T)
  | 0, _, _ => (ρ_ D.T).hom ≫ (λ_ D.T).inv
  | _ + 1, S, i =>
      crossPairBar (segmentCrossBar D (S 0) i) (segmentsCrossBar (fun s => S s.succ) i)

/-- With one or more segments these are the crossings of the slots. -/
theorem segmentsCross_eq : ∀ {m : ℕ} (S : Fin (m + 1) → C) (i : Fin 2),
    segmentsCross D S i = slotsCrossing fun s => segmentCross D (S s) i
  | 0, S, i => by
    simp only [segmentsCross, slotsCrossing, crossPair]; dsimp [slotsObj]; monoidal
  | _ + 1, S, i =>
    congrArg (crossPair (segmentCross D (S 0) i)) (segmentsCross_eq (fun s => S s.succ) i)

/-- With one or more segments the crossings back are those of the slots. -/
theorem segmentsCrossBar_eq : ∀ {m : ℕ} (S : Fin (m + 1) → C) (i : Fin 2),
    segmentsCrossBar D S i = slotsCrossingBar fun s => segmentCrossBar D (S s) i
  | 0, S, i => by
    simp only [segmentsCrossBar, slotsCrossingBar, crossPairBar]; dsimp [slotsObj]; monoidal
  | _ + 1, S, i =>
    congrArg (crossPairBar (segmentCrossBar D (S 0) i))
      (segmentsCrossBar_eq (fun s => S s.succ) i)

/-- **The flips of the gaps of a block** bring it to the strands of a region. -/
def blockFlip : ∀ {n : ℕ} (S : Fin n → C),
    restBlock D S ⟶ regionStrands D (slotsObj fun s => pipeStrands D (S s))
  | 0, _ => dualStrandBar D (D.sheetBimodule 1) D.vertex ≫ (D.Tᘁ : C) ◁ (λ_ D.T).inv
  | _ + 1, S => (dualStrandBar D (D.sheetBimodule 1) D.vertex ⊗ₘ
      (innerPipe D (S 0) ◁ blockFlip fun s => S s.succ)) ≫
        (flipShift D.T (D.Tᘁ : C) (innerPipe D (S 0)) _).hom

/-- The brackets of the first flip pass the crossings of a region. -/
theorem flipShift_regionCross (S N : C) (i : Fin 2) (c : Fin 2 → (N ⊗ D.T ⟶ D.T ⊗ N)) :
    (flipShift D.T (D.Tᘁ : C) (innerPipe D S) N).hom ▷ D.T ≫
        regionCross D (fun j => crossPair (segmentCross D S j) (c j)) i =
      crossPair (gapFlipCross D i) (crossPair (slotRestCross D S i) (regionCross D c i)) ≫
        D.T ◁ (flipShift D.T (D.Tᘁ : C) (innerPipe D S) N).hom := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals
    simp only [regionCross, segmentCross, gapFlipCross, slotRestCross, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact flipShift_cross ..

/-- The brackets of the first flip pass the crossings back of a region. -/
theorem flipShift_regionCrossBar (S N : C) (i : Fin 2) (c : Fin 2 → (D.T ⊗ N ⟶ N ⊗ D.T)) :
    D.T ◁ (flipShift D.T (D.Tᘁ : C) (innerPipe D S) N).hom ≫
        regionCrossBar D (fun j => crossPairBar (segmentCrossBar D S j) (c j)) i =
      crossPairBar (gapFlipCrossBar D i)
          (crossPairBar (slotRestCrossBar D S i) (regionCrossBar D c i)) ≫
        (flipShift D.T (D.Tᘁ : C) (innerPipe D S) N).hom ▷ D.T := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals
    simp only [regionCrossBar, segmentCrossBar, gapFlipCrossBar, slotRestCrossBar,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact flipShift_crossBar ..

/-- **The flips of a block pass a line of either sheet.** -/
theorem blockFlip_cross : ∀ {n : ℕ} (S : Fin n → C) (i : Fin 2),
    blockFlip D S ▷ D.T ≫ regionCross D (fun j => segmentsCross D S j) i =
      restCross D S i ≫ D.T ◁ blockFlip D S
  | 0, S, i => by
    have h := gapFlip_cross D i
    have u : ((D.Tᘁ : C) ◁ (λ_ D.T).inv) ▷ D.T ≫
        regionCross D (fun j => segmentsCross D S j) i =
        gapFlipCross D i ≫ D.T ◁ ((D.Tᘁ : C) ◁ (λ_ D.T).inv) := by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      all_goals exact crossPair_unit ..
    change (_ ≫ _) ▷ D.T ≫ _ = gapRestCross D i ≫ D.T ◁ (_ ≫ _)
    rw [comp_whiskerRight_assoc]
    refine (congrArg (_ ≫ ·) u).trans ?_
    rw [reassoc_of% h, MonoidalCategory.whiskerLeft_comp]
  | _ + 1, S, i => by
    have h := crossPair_natural (f := 𝟙 (innerPipe D (S 0))) (a := slotRestCross D (S 0) i)
      (a' := slotRestCross D (S 0) i) (by simp) (blockFlip_cross (fun s => S s.succ) i)
    rw [id_tensorHom] at h
    change (_ ≫ _) ▷ D.T ≫ regionCross D (fun j => crossPair _ _) i = _ ≫ D.T ◁ (_ ≫ _)
    refine (congrArg (· ≫ _) (comp_whiskerRight ..)).trans ((Category.assoc ..).trans
      ((congrArg (_ ≫ ·) (flipShift_regionCross D (S 0) _ i _)).trans ?_))
    refine (Category.assoc ..).symm.trans ((congrArg (· ≫ _)
      (crossPair_natural (gapFlip_cross D i) h)).trans ?_)
    exact (Category.assoc ..).trans (congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_comp ..).symm)

/-- **The flips of a block pass a line back.** -/
theorem blockFlip_crossBar : ∀ {n : ℕ} (S : Fin n → C) (i : Fin 2),
    D.T ◁ blockFlip D S ≫ regionCrossBar D (fun j => segmentsCrossBar D S j) i =
      restCrossBar D S i ≫ blockFlip D S ▷ D.T
  | 0, S, i => by
    have h := gapFlip_crossBar D i
    have u : D.T ◁ ((D.Tᘁ : C) ◁ (λ_ D.T).inv) ≫
        regionCrossBar D (fun j => segmentsCrossBar D S j) i =
        gapFlipCrossBar D i ≫ ((D.Tᘁ : C) ◁ (λ_ D.T).inv) ▷ D.T := by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      all_goals exact crossPairBar_unit ..
    change D.T ◁ (_ ≫ _) ≫ _ = gapRestCrossBar D i ≫ (_ ≫ _) ▷ D.T
    rw [MonoidalCategory.whiskerLeft_comp_assoc]
    refine (congrArg (_ ≫ ·) u).trans ?_
    rw [reassoc_of% h, comp_whiskerRight]
  | _ + 1, S, i => by
    have h := crossPairBar_natural (f := 𝟙 (innerPipe D (S 0)))
      (a := slotRestCrossBar D (S 0) i) (a' := slotRestCrossBar D (S 0) i) (by simp)
      (blockFlip_crossBar (fun s => S s.succ) i)
    rw [id_tensorHom] at h
    change D.T ◁ (_ ≫ _) ≫ regionCrossBar D (fun j => crossPairBar _ _) i = _ ≫ (_ ≫ _) ▷ D.T
    refine (congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_comp ..)).trans
      ((Category.assoc ..).trans
        ((congrArg (_ ≫ ·) (flipShift_regionCrossBar D (S 0) _ i _)).trans ?_))
    refine (Category.assoc ..).symm.trans ((congrArg (· ≫ _)
      (crossPairBar_natural (gapFlip_crossBar D i) h)).trans ?_)
    exact (Category.assoc ..).trans (congrArg (_ ≫ ·) (comp_whiskerRight ..).symm)

variable {n : ℕ} (S : Fin n → C)

/-- **The loop of a line round a coupon on a block at rest.** -/
def restLoop (i : Fin 2) (E : restBlock D S ⟶ restBlock D S) :
    restBlock D S ⟶ restBlock D S :=
  loop θ (restBlock D S ◁ D.bubbleWeight ≫ restCross D S i ≫ D.T ◁ E ≫ restCrossBar D S i)

/-- **The flips of a block carry the loop to the loop round the region.** -/
theorem blockFlip_regionLoop (i : Fin 2) {E : restBlock D S ⟶ restBlock D S}
    {E' : regionStrands D (slotsObj fun s => pipeStrands D (S s)) ⟶
      regionStrands D (slotsObj fun s => pipeStrands D (S s))}
    (h : blockFlip D S ≫ E' = E ≫ blockFlip D S) :
    blockFlip D S ≫ regionLoop D (segmentsCross D S) (segmentsCrossBar D S) i E' =
      restLoop D S i E ≫ blockFlip D S := by
  have c := blockFlip_cross D S i
  have b := blockFlip_crossBar D S i
  rw [regionLoop, restLoop, ← loop_whiskerRight_comp, ← loop_comp_whiskerRight]
  congr 1
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc, reassoc_of% c, ← MonoidalCategory.whiskerLeft_comp_assoc, h,
    MonoidalCategory.whiskerLeft_comp_assoc, b]

end FieldTheoryResults.Orbifold

end

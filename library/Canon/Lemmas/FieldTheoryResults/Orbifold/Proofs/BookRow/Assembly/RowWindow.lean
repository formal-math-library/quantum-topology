/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.RowLines
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.RowWindows
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.BlocksJoined

/-!
# Windows of the sweep closed

An operator on the word of a region of the sweep that the turned flips of its gaps carry to an
operator of the region passes the closed row as soon as the segments of the region, with their
weights, carry that operator to a morphism of `C_A`.  The closed row carries it to that morphism
on the window of pipes, and operators on several regions to the morphisms on their windows.

## Main definitions

* `FieldTheoryResults.Orbifold.regionOp`: an operator on the block at rest, on the word of its region.
* `FieldTheoryResults.Orbifold.regionSegmentsOp`: an operator of a region, on the segments of its window.

## Main results

* `FieldTheoryResults.Orbifold.windowOp_segmentsMap`: a window before the segments are mapped.
* `FieldTheoryResults.Orbifold.blockOp_gapsClose`: a region of the sweep through the closed gaps.
* `FieldTheoryResults.Orbifold.blocksOp_rowClose`, `conj_rowClose`: regions of the sweep through the closed
  row, in the order of the sweep and at rest.
-/

open CategoryTheory MonoidalCategory BraidedCategory Autonomous
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.SpecialOrbifoldDatum.CrossingObject (pairProj pairIncl comp_fst)
open DefectTQFT.BookCells (couponFront)
open TangleB.RibbonCat (signedObj)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

attribute [local instance] CrossingObject.monoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- An operator on the word of a region, from one on the block at rest. -/
abbrev regionOp {g : ℕ} (sl : Fin g → C)
    (X : restBlock D (fun s => ((sl s)ᘁ : C)) ⟶ restBlock D fun s => ((sl s)ᘁ : C)) :
    listObj sweepObj (regionWord D.T sl) ⟶ listObj sweepObj (regionWord D.T sl) :=
  (restWord D sl).hom ≫ X ≫ (restWord D sl).inv

variable [IsIdempotentComplete C]

/-- An operator of a region, on the strands of the segments of its window. -/
abbrev regionSegmentsOp {g : ℕ} (S : Fin (g + 2) → C)
    (Y : regionStrands D (slotsObj fun s : Fin g => pipeStrands D (S ⟨s + 1, by omega⟩)) ⟶
      regionStrands D (slotsObj fun s : Fin g => pipeStrands D (S ⟨s + 1, by omega⟩))) :
    slotsObj (fun s => pipeStrands D (S s)) ⟶ slotsObj fun s => pipeStrands D (S s) :=
  (rowBlockStrands S).hom ≫ regionEmbed D (S 0) (S ⟨0 + g + 1, by omega⟩) Y ≫
    (rowBlockStrands S).inv

/-- **An operator on a window passes the maps of the segments** when those of the window carry it
to a morphism of `C_A`. -/
theorem windowOp_segmentsMap {a g m n : ℕ} (h : m + (g + 1) + a = n + 1) (S : Fin (n + 1) → C)
    {Z : slotsObj (fun j : Fin (g + 1) => pipeStrands D (S ⟨j + a, by omega⟩)) ⟶
      slotsObj (fun j : Fin (g + 1) => pipeStrands D (S ⟨j + a, by omega⟩))}
    {f : slotsObj (fun j : Fin (g + 1) => pipeObject D (S ⟨j + a, by omega⟩)) ⟶
      slotsObj (fun j : Fin (g + 1) => pipeObject D (S ⟨j + a, by omega⟩))}
    (hZ : Z ≫ segmentsMap D (fun j : Fin (g + 1) => S ⟨j + a, by omega⟩) =
      segmentsMap D _ ≫ f.1) :
    windowOp a (g + 1) m h (fun s => pipeStrands D (S s)) Z ≫ segmentsMap D S =
      segmentsMap D S ≫ (windowOp a (g + 1) m h (fun s => pipeObject D (S s)) f).1 := by
  let u : ∀ T, pipeStrands D T ⟶ pipeStrands D T := fun T =>
    (outerWeight D).hom ▷ innerPipe D T ⊗ₘ (D.sheetWeight 0).invᘁ
  let v : ∀ T, pipeStrands D T ⟶ pipeStrands D T := fun T =>
    (outerWeight D).inv ▷ innerPipe D T ⊗ₘ (D.sheetWeight 0).homᘁ
  have uv : ∀ T, u T ≫ v T = 𝟙 _ := fun T => by
    simp only [u, v, tensorHom_comp_tensorHom, ← comp_whiskerRight, ← comp_rightAdjointMate,
      Iso.hom_inv_id, id_whiskerRight, rightAdjointMate_id, id_tensorHom_id]
  have split : ∀ {N : ℕ} (W : Fin (N + 1) → C),
      segmentsMap D W = slotsMap (fun s => u (W s)) ≫ rowProj W := fun W => by
    rw [rowProj, ← Category.assoc, slotsMap_comp]
    rfl
  have vu : ∀ T, v T ≫ u T = 𝟙 _ := fun T => by
    simp only [u, v, tensorHom_comp_tensorHom, ← comp_whiskerRight, ← comp_rightAdjointMate,
      Iso.inv_hom_id, id_whiskerRight, rightAdjointMate_id, id_tensorHom_id]
  let W : Fin (g + 1) → C := fun j => S ⟨j + a, by omega⟩
  let Z' := slotsMap (fun j => v (W j)) ≫ Z ≫ slotsMap (fun j => u (W j))
  have pass : Z ≫ slotsMap (fun j => u (W j)) = slotsMap (fun j => u (W j)) ≫ Z' := by
    simp only [Z']
    rw [← Category.assoc, slotsMap_comp, funext fun j => uv (W j), slotsMap_id, Category.id_comp]
  have hZ' : Z' ≫ rowProj W = rowProj W ≫ f.1 := by
    simp only [Z', Category.assoc]
    rw [← split W, hZ, ← Category.assoc, split W, ← Category.assoc, slotsMap_comp,
      funext fun j => vu (W j), slotsMap_id, Category.id_comp]
  rw [split, reassoc_of% windowOp_natural a (g + 1) m h (fun s => u (S s)) Z Z' pass,
    windowOp_rowProj h S hZ', Category.assoc]

omit [IsIdempotentComplete C] in
/-- A morphism of `C_A` passes the contraction at the right end. -/
theorem endRight_whiskerRight {P P' : D.CrossingObject} (f : P ⟶ P') :
    endRight D P ≫ f.1 ▷ _ = f.1 ▷ _ ≫ endRight D P' := by
  simp only [endRight, ← tensorHom_id]
  refine (contraction_natural f.2.2.1 ?_).symm
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]

variable {D} {g : ℕ}

omit [IsIdempotentComplete C] in
/-- A region behind the first slot passes the flips after the first gap. -/
theorem blockOp_segmentsLines_zero {m n : ℕ} (h : m + (g + 2) + 0 = n) (sl : Fin n → C)
    {pre post : List (SweepLetter C)}
    (hW : gapsTail D.T sl = pre ++ (regionWord D.T
      (fun k : Fin g => sl ⟨(k + 1) + 0, by omega⟩) ++ post))
    (hp : pre.length = 3)
    {X : restBlock D (fun k : Fin g => ((sl ⟨(k + 1) + 0, by omega⟩)ᘁ : C)) ⟶
      restBlock D fun k : Fin g => ((sl ⟨(k + 1) + 0, by omega⟩)ᘁ : C)}
    {Y : regionStrands D (slotsObj fun k : Fin g =>
        pipeStrands D ((sl ⟨(k + 1) + 0, by omega⟩)ᘁ : C)) ⟶
      regionStrands D (slotsObj fun k : Fin g =>
        pipeStrands D ((sl ⟨(k + 1) + 0, by omega⟩)ᘁ : C))}
    (hY : X ≫ turnedFlip D _ = turnedFlip D _ ≫ Y) :
    D.T ◁ ((castIso sweepObj hW).hom ≫ blockOp sweepObj pre (regionOp D _ X) post ≫
        (castIso sweepObj hW.symm).hom) ≫ segmentsLines D sl =
      segmentsLines D sl ≫ (windowOp 0 (g + 2) m h (fun s => pipeStrands D ((sl s)ᘁ : C))
        (regionSegmentsOp D (fun j : Fin (g + 2) => ((sl ⟨j + 0, by omega⟩)ᘁ : C)) Y)) ▷
          (D.T ⊗ (D.T ⊗ 𝟙_ C)) := by
  subst h
  let rest : Fin (m + (g + 1)) → C := fun s => sl s.succ
  have split := gapsLines_split D (g := g) (m := m) rfl rest
  have word : gapsTail D.T sl = slotWord D.T (sl 0) ++ gapsWord D.T rest := rfl
  obtain rfl : pre = slotWord D.T (sl 0) := by
    have e := congrArg (List.take 3) (hW.symm.trans word)
    simpa [List.take_append, hp] using e
  obtain rfl : post = slotWord D.T (rest ⟨0 + g, by omega⟩) ++
      gapsWord D.T fun j : Fin m => rest ⟨j + (g + 1), by omega⟩ :=
    List.append_cancel_left (List.append_cancel_left (hW.symm.trans
      (word.trans (congrArg _ (gapsWord_region D.T (g := g) (m := m) rfl rest)))))
  have step : ∀ {W post : List (SweepLetter C)} {w : List (SweepLetter C)} (e : W = w ++ post)
      {B V Z : C} (b : listObj sweepObj w ≅ B) (turn : B ⟶ V) {P : C}
      (K : listObj sweepObj post ⟶ P) (r : V ⊗ P ⟶ Z) (G : listObj sweepObj W ⟶ Z)
      (x : B ⟶ B) (y : V ⟶ V),
      (castIso sweepObj e.symm).hom ≫ G =
        (appIso sweepObj w post).hom ≫ ((b.hom ≫ turn) ⊗ₘ K) ≫ r →
      x ≫ turn = turn ≫ y →
      (castIso sweepObj e).hom ≫ blockOp sweepObj [] (b.hom ≫ x ≫ b.inv) post ≫
          (castIso sweepObj e.symm).hom ≫ G =
        (castIso sweepObj e).hom ≫ (appIso sweepObj w post).hom ≫ ((b.hom ≫ turn) ⊗ₘ K) ≫
          y ▷ P ≫ r := by
    intro W post w e B V Z b turn P K r G x y hG hx
    subst e
    simp only [castIso_refl, Iso.refl_hom, Category.id_comp] at hG ⊢
    rw [hG]
    change ((appIso sweepObj w post).hom ≫ (b.hom ≫ x ≫ b.inv) ▷ _ ≫
      (appIso sweepObj w post).inv) ≫ 𝟙 (listObj sweepObj (w ++ post)) ≫ _ = _
    simp only [Category.assoc, Category.id_comp, Iso.inv_hom_id_assoc]
    refine congrArg (_ ≫ ·) ?_
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc]
    simp [hx]
  have words : ∀ {t s q : SweepLetter C} {W v : List (SweepLetter C)} (e : W = v)
      (e' : t :: s :: q :: W = t :: s :: q :: v) {F : listObj sweepObj v ⟶ listObj sweepObj v},
      (castIso sweepObj e').hom ≫ sweepObj t ◁ sweepObj s ◁ sweepObj q ◁ F ≫
          (castIso sweepObj e'.symm).hom =
        sweepObj t ◁ sweepObj s ◁ sweepObj q ◁
          ((castIso sweepObj e).hom ≫ F ≫ (castIso sweepObj e.symm).hom) := by
    intro t s q W v e e' F
    subst e
    simp
  have key : ∀ {T Q S₀ S₁ N N' M Z R : C}
      (e : N' ≅ N ⊗ (T ⊗ ((T ⊗ S₁) ⊗ Q)) ⊗ Q) (sp : Z ≅ N' ⊗ M)
      (Y : Q ⊗ (N ⊗ T) ⟶ Q ⊗ (N ⊗ T)),
      T ◁ T ◁ S₀ ◁ Q ◁ (Y ▷ (T ⊗ (S₁ ⊗ (Q ⊗ (Q ⊗ (M ⊗ R))))) ≫ (regionTailShift e).hom ≫
            Q ◁ (sp.inv ▷ R)) ≫
          (whiskerLeftIso T ((α_ T S₀ _).symm ≪≫ (α_ (T ⊗ S₀) Q _).symm) ≪≫
            (α_ T ((T ⊗ S₀) ⊗ Q) _).symm ≪≫ (α_ _ Q (Z ⊗ R)).symm).hom ≫ (α_ _ _ _).inv =
        T ◁ T ◁ S₀ ◁ Q ◁ ((regionTailShift e).hom ≫ Q ◁ (sp.inv ▷ R)) ≫
          (whiskerLeftIso T ((α_ T S₀ _).symm ≪≫ (α_ (T ⊗ S₀) Q _).symm) ≪≫
            (α_ T ((T ⊗ S₀) ⊗ Q) _).symm ≪≫ (α_ _ Q (Z ⊗ R)).symm).hom ≫ (α_ _ _ _).inv ≫
          (((((T ⊗ ((T ⊗ S₀) ⊗ Q)) ⊗ Q) ◁ sp.hom ≫ (α_ _ _ _).inv) ≫
            ((whiskerLeftIso ((T ⊗ ((T ⊗ S₀) ⊗ Q)) ⊗ Q) e ≪≫
                (blockShift T Q S₀ S₁ N).symm).hom ≫
              ((((T ⊗ T) ⊗ S₀) ⊗ Q) ◁ ((((Y ▷ T) ▷ S₁) ▷ Q) ▷ Q)) ≫
              (whiskerLeftIso ((T ⊗ ((T ⊗ S₀) ⊗ Q)) ⊗ Q) e ≪≫
                (blockShift T Q S₀ S₁ N).symm).inv) ▷ M ≫
            (α_ _ _ _).hom ≫ ((T ⊗ ((T ⊗ S₀) ⊗ Q)) ⊗ Q) ◁ sp.inv)) ▷ R := by
    intro T Q S₀ S₁ N N' M Z R e sp Y
    let W₀ := (T ⊗ ((T ⊗ S₀) ⊗ Q)) ⊗ Q
    let P := (T ⊗ ((T ⊗ S₁) ⊗ Q)) ⊗ Q
    let si : ∀ X : C, T ⊗ (T ⊗ (S₀ ⊗ (Q ⊗ (Q ⊗ (X ⊗ R))))) ⟶ (W₀ ⊗ X) ⊗ R := fun X =>
      (whiskerLeftIso T ((α_ T S₀ _).symm ≪≫ (α_ (T ⊗ S₀) Q _).symm) ≪≫
        (α_ T ((T ⊗ S₀) ⊗ Q) _).symm ≪≫ (α_ _ Q (X ⊗ R)).symm).hom ≫ (α_ _ _ _).inv
    let shift : (Q ⊗ (N ⊗ T)) ⊗ (T ⊗ (S₁ ⊗ (Q ⊗ (Q ⊗ (M ⊗ R))))) ⟶
        Q ⊗ (((N ⊗ P) ⊗ M) ⊗ R) :=
      (⊗𝟙 : (Q ⊗ (N ⊗ T)) ⊗ (T ⊗ (S₁ ⊗ (Q ⊗ (Q ⊗ (M ⊗ R))))) ≅
        Q ⊗ (((N ⊗ P) ⊗ M) ⊗ R)).hom
    have nat : ∀ {X X' : C} (f : X ⟶ X'),
        T ◁ T ◁ S₀ ◁ Q ◁ Q ◁ (f ▷ R) ≫ si X' = si X ≫ (W₀ ◁ f) ▷ R := fun f => by
      simp only [si, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
      monoidal
    let emb := (((T ⊗ T) ⊗ S₀) ⊗ Q) ◁ ((((Y ▷ T) ▷ S₁) ▷ Q) ▷ Q)
    have core : T ◁ T ◁ S₀ ◁ Q ◁ (Y ▷ _ ≫ shift) ≫ si ((N ⊗ P) ⊗ M) =
        T ◁ T ◁ S₀ ◁ Q ◁ shift ≫ si _ ≫ ((α_ W₀ (N ⊗ P) M).inv ≫
          ((blockShift T Q S₀ S₁ N).inv ≫ emb ≫ (blockShift T Q S₀ S₁ N).hom) ▷ M ≫
            (α_ W₀ (N ⊗ P) M).hom) ▷ R := by
      simp only [shift, si, emb, W₀, P, blockShift, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
      monoidal
    let c : (N ⊗ P) ⊗ M ⟶ Z := e.inv ▷ M ≫ sp.inv
    have cut : (regionTailShift (T := T) (R := R) e).hom ≫ Q ◁ (sp.inv ▷ R) =
        shift ≫ Q ◁ (c ▷ R) := by
      simp [regionTailShift, shift, c, P]
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (Category.assoc _ _ _))
    change T ◁ T ◁ S₀ ◁ Q ◁ (Y ▷ _ ≫ _) ≫ si Z = _ ≫ si Z ≫ _
    rw [cut, ← Category.assoc (Y ▷ _) shift]
    simp only [MonoidalCategory.whiskerLeft_comp _ (Y ▷ _ ≫ shift),
      MonoidalCategory.whiskerLeft_comp _ shift, MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc, nat, reassoc_of% nat]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at core
    rw [reassoc_of% core]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
    rw [← comp_whiskerRight, ← comp_whiskerRight]
    refine congrArg (· ▷ R) ?_
    have conj : ∀ {W X X' B Z M : C} (e : X' ≅ X) (sp : Z ≅ X' ⊗ M) (b : B ≅ W ⊗ X) (E : B ⟶ B),
        ((α_ W X M).inv ≫ (b.inv ≫ E ≫ b.hom) ▷ M ≫ (α_ W X M).hom) ≫
            W ◁ (e.inv ▷ M ≫ sp.inv) =
          W ◁ (e.inv ▷ M ≫ sp.inv) ≫ ((W ◁ sp.hom ≫ (α_ _ _ _).inv) ≫
            ((whiskerLeftIso W e ≪≫ b.symm).hom ≫ E ≫ (whiskerLeftIso W e ≪≫ b.symm).inv) ▷ M ≫
              (α_ _ _ _).hom ≫ W ◁ sp.inv) := by
      intro W X X' B Z M e sp b E
      simp only [Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
        Iso.symm_hom, Iso.symm_inv, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
        Category.assoc, MonoidalCategory.whiskerLeft_inv_hom_assoc]
      rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc (W ◁ e.inv),
        MonoidalCategory.whiskerLeft_inv_hom, id_whiskerRight, Category.id_comp,
        ← associator_naturality_middle_assoc]
    have hh := conj e sp (blockShift T Q S₀ S₁ N) emb
    simp only [Category.assoc] at hh ⊢
    exact hh
  let op : listObj sweepObj (gapsWord D.T rest) ⟶ listObj sweepObj (gapsWord D.T rest) :=
    (castIso sweepObj (gapsWord_region D.T (g := g) (m := m) rfl rest)).hom ≫
      blockOp sweepObj [] (regionOp D _ X) _ ≫
      (castIso sweepObj (gapsWord_region D.T (g := g) (m := m) rfl rest).symm).hom
  have hop : (castIso sweepObj hW).hom ≫ blockOp sweepObj (slotWord D.T (sl 0))
        (regionOp D _ X) _ ≫ (castIso sweepObj hW.symm).hom =
      D.T ◁ ((sl 0)ᘁ : C) ◁ (D.Tᘁ : C) ◁ op :=
    words (gapsWord_region D.T (g := g) (m := m) rfl rest) hW
  have pass := step (gapsWord_region D.T (g := g) (m := m) rfl rest)
    (restWord D fun k : Fin g => rest ⟨k, by omega⟩) _ _ _ (gapsLines D rest) X Y
    split hY
  have lines : gapsLines D rest =
      (castIso sweepObj (gapsWord_region D.T (g := g) (m := m) rfl rest)).hom ≫ _ :=
    (Iso.inv_comp_eq _).1 ((congrArg (· ≫ gapsLines D rest) (castIso_inv sweepObj _)).trans split)
  have final : ∀ {T S Q U V Y Z : C} {op : U ⟶ U} {G : U ⟶ Y} {c : U ⟶ V} {y : V ⟶ V}
      {r : V ⟶ Y} {si : T ⊗ (T ⊗ (S ⊗ (Q ⊗ Y))) ⟶ Z} {w : Z ⟶ Z},
      op ≫ G = c ≫ y ≫ r → G = c ≫ r →
      T ◁ T ◁ S ◁ Q ◁ (y ≫ r) ≫ si = T ◁ T ◁ S ◁ Q ◁ r ≫ si ≫ w →
      T ◁ T ◁ S ◁ Q ◁ op ≫ T ◁ T ◁ S ◁ Q ◁ G ≫ si = (T ◁ T ◁ S ◁ Q ◁ G ≫ si) ≫ w := by
    intro T S Q U V Y Z op G c y r si w h₁ h₂ h₃
    have e : T ◁ T ◁ S ◁ Q ◁ op ≫ T ◁ T ◁ S ◁ Q ◁ G = T ◁ T ◁ S ◁ Q ◁ c ≫
        T ◁ T ◁ S ◁ Q ◁ (y ≫ r) := by
      simp only [← MonoidalCategory.whiskerLeft_comp, h₁]
    rw [reassoc_of% e, h₃, h₂]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have k := key (R := D.T ⊗ (D.T ⊗ 𝟙_ C)) (S₀ := ((sl 0)ᘁ : C))
    (slotsSplit g 1 (Nat.add_comm 1 g)
        (fun s : Fin (g + 1) => pipeStrands D ((rest ⟨s, by omega⟩)ᘁ : C)) ≪≫
      whiskerLeftIso _ (ρ_ _))
    (slotsSplit (g + 1) m rfl fun s => pipeStrands D ((rest s)ᘁ : C)) Y
  have assoc : ∀ {A B E F G : C} (a : A ⟶ B) (b : B ⟶ E) (c : E ⟶ F) (d : F ⟶ G),
      a ≫ b ≫ c ≫ d = (a ≫ b ≫ c) ≫ d := fun a b c d => by simp
  have e : slotsSplit (g + 2) m rfl (fun s => pipeStrands D ((sl s)ᘁ : C)) =
      whiskerLeftIso _ (slotsSplit (g + 1) m rfl fun s => pipeStrands D ((rest s)ᘁ : C)) ≪≫
        (α_ _ _ _).symm :=
    Iso.ext (slotsSplit_succ _ _)
  rw [hop, segmentsLines_succ, windowOp_zero]
  erw [e]
  refine final ((assoc _ _ _ _).symm.trans (pass.trans (assoc _ _ _ _)))
    (lines.trans (assoc _ _ _ _)) ?_
  rw [Category.assoc]
  exact k

omit [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C] [IsIdempotentComplete C] in
/-- An operator on a word behind five letters. -/
theorem blockOp_five {x y z s q : SweepLetter C} {W pre post mid : List (SweepLetter C)}
    (e : W = pre ++ (mid ++ post))
    (e' : x :: y :: z :: s :: q :: W = (x :: y :: z :: s :: q :: pre) ++ (mid ++ post))
    (F : listObj sweepObj mid ⟶ listObj sweepObj mid) :
    (castIso sweepObj e').hom ≫ blockOp sweepObj (x :: y :: z :: s :: q :: pre) F post ≫
        (castIso sweepObj e'.symm).hom =
      sweepObj x ◁ sweepObj y ◁ sweepObj z ◁ sweepObj s ◁ sweepObj q ◁
        ((castIso sweepObj e).hom ≫ blockOp sweepObj pre F post ≫
          (castIso sweepObj e.symm).hom) := by
  subst e
  simp [blockOp, listWhiskerLeft]

omit [IsIdempotentComplete C] in
/-- **A region of the sweep passes the flips after the first gap.** -/
theorem blockOp_segmentsLines : ∀ {a m n : ℕ} (h : m + (g + 2) + a = n) (sl : Fin n → C)
    {pre post : List (SweepLetter C)}
    (hW : gapsTail D.T sl = pre ++ (regionWord D.T
      (fun k : Fin g => sl ⟨(k + 1) + a, by omega⟩) ++ post))
    (_ : pre.length = 5 * a + 3)
    {X : restBlock D (fun k : Fin g => ((sl ⟨(k + 1) + a, by omega⟩)ᘁ : C)) ⟶
      restBlock D fun k : Fin g => ((sl ⟨(k + 1) + a, by omega⟩)ᘁ : C)}
    {Y : regionStrands D (slotsObj fun k : Fin g =>
        pipeStrands D ((sl ⟨(k + 1) + a, by omega⟩)ᘁ : C)) ⟶
      regionStrands D (slotsObj fun k : Fin g =>
        pipeStrands D ((sl ⟨(k + 1) + a, by omega⟩)ᘁ : C))}
    (_ : X ≫ turnedFlip D _ = turnedFlip D _ ≫ Y),
    D.T ◁ ((castIso sweepObj hW).hom ≫ blockOp sweepObj pre (regionOp D _ X) post ≫
        (castIso sweepObj hW.symm).hom) ≫ segmentsLines D sl =
      segmentsLines D sl ≫ (windowOp a (g + 2) m h (fun s => pipeStrands D ((sl s)ᘁ : C))
        (regionSegmentsOp D (fun j : Fin (g + 2) => ((sl ⟨j + a, by omega⟩)ᘁ : C)) Y)) ▷
          (D.T ⊗ (D.T ⊗ 𝟙_ C))
  | 0, m, n, h, sl, pre, post, hW, hp, X, Y, hY => blockOp_segmentsLines_zero h sl hW hp hY
  | a + 1, m, n, h, sl, pre, post, hW, hp, X, Y, hY => by
    obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨m + (g + 2) + a, by omega⟩
    have h' : m + (g + 2) + a = N := by omega
    match pre, hp with
    | x :: y :: z :: s :: q :: pre, hp =>
      simp only [List.length_cons] at hp
      have word : gapsTail D.T sl = slotWord D.T (sl 0) ++ (gapWord D.T ++
        gapsTail D.T fun s => sl s.succ) := rfl
      have e := hW.symm.trans word
      simp only [slotWord, gapWord, List.cons_append, List.nil_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl, rfl, e⟩ := e
      have ih := blockOp_segmentsLines h' (fun s => sl s.succ) e.symm (by omega) hY
      have deep : ∀ {T S Q U V P Z : C} (f : T ⊗ Q ⟶ Q ⊗ T) (F : U ⟶ U) (L : T ⊗ U ⟶ V ⊗ P)
          (si : T ⊗ (T ⊗ (S ⊗ (Q ⊗ (Q ⊗ (V ⊗ P))))) ⟶ Z ⊗ P) (w : V ⟶ V) (w' : Z ⟶ Z),
          T ◁ F ≫ L = L ≫ w ▷ P →
          T ◁ T ◁ S ◁ Q ◁ Q ◁ (w ▷ P) ≫ si = si ≫ w' ▷ P →
          T ◁ T ◁ S ◁ Q ◁ T ◁ Q ◁ F ≫
              T ◁ T ◁ S ◁ Q ◁ (couponFront f U ≫ Q ◁ L) ≫ si =
            (T ◁ T ◁ S ◁ Q ◁ (couponFront f U ≫ Q ◁ L) ≫ si) ≫ w' ▷ P := by
        intro T S Q U V P Z f F L si w w' hF hw
        have front : T ◁ Q ◁ F ≫ couponFront f U = couponFront f U ≫ Q ◁ T ◁ F := by
          simp only [couponFront, Category.assoc]
          rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
            associator_naturality_right]
        have e : T ◁ Q ◁ F ≫ couponFront f U ≫ Q ◁ L =
            (couponFront f U ≫ Q ◁ L) ≫ Q ◁ (w ▷ P) := by
          rw [reassoc_of% front, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hF,
            MonoidalCategory.whiskerLeft_comp]
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp,
          ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, e]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, hw]
      have nat : ∀ {T S Q V V' P : C} (w : V ⟶ V'),
          T ◁ T ◁ S ◁ Q ◁ Q ◁ (w ▷ P) ≫
              ((whiskerLeftIso T ((α_ T S _).symm ≪≫ (α_ (T ⊗ S) Q _).symm) ≪≫
                (α_ T ((T ⊗ S) ⊗ Q) _).symm ≪≫ (α_ _ Q (V' ⊗ P)).symm).hom ≫ (α_ _ _ _).inv) =
            ((whiskerLeftIso T ((α_ T S _).symm ≪≫ (α_ (T ⊗ S) Q _).symm) ≪≫
                (α_ T ((T ⊗ S) ⊗ Q) _).symm ≪≫ (α_ _ Q (V ⊗ P)).symm).hom ≫ (α_ _ _ _).inv) ≫
              (((T ⊗ ((T ⊗ S) ⊗ Q)) ⊗ Q) ◁ w) ▷ P := by
        intro T S Q V V' P w
        simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
        monoidal
      refine (congrArg (fun z => D.T ◁ z ≫ _) (blockOp_five e.symm hW _)).trans ?_
      rw [windowOp_succ]
      exact deep _ _ _ _ _ _ ih (nat _)

variable {n : ℕ} (sl : Fin n → C) {a m : ℕ}

omit [IsIdempotentComplete C] in
/-- A region of the sweep passes the flips at the gaps. -/
theorem blockOp_gapsLines (h : m + (g + 2) + a = n) {pre post : List (SweepLetter C)}
    (hW : sweepWord D.T sl = pre ++ (regionWord D.T
      (fun k : Fin g => sl ⟨(k + 1) + a, by omega⟩) ++ post))
    (hp : pre.length = 5 * a + 6)
    {X : restBlock D (fun k : Fin g => ((sl ⟨(k + 1) + a, by omega⟩)ᘁ : C)) ⟶
      restBlock D fun k : Fin g => ((sl ⟨(k + 1) + a, by omega⟩)ᘁ : C)}
    {Y : regionStrands D (slotsObj fun k : Fin g =>
        pipeStrands D ((sl ⟨(k + 1) + a, by omega⟩)ᘁ : C)) ⟶
      regionStrands D (slotsObj fun k : Fin g =>
        pipeStrands D ((sl ⟨(k + 1) + a, by omega⟩)ᘁ : C))}
    (hY : X ≫ turnedFlip D _ = turnedFlip D _ ≫ Y) :
    ((castIso sweepObj hW).hom ≫ blockOp sweepObj pre (regionOp D _ X) post ≫
        (castIso sweepObj hW.symm).hom) ≫ (D.Tᘁ : C) ◁ gapsLines D sl =
      (D.Tᘁ : C) ◁ gapsLines D sl ≫ (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁
        (windowOp a (g + 2) m h (fun s => pipeStrands D ((sl s)ᘁ : C))
          (regionSegmentsOp D (fun j : Fin (g + 2) => ((sl ⟨j + a, by omega⟩)ᘁ : C)) Y)) ▷
            (D.T ⊗ (D.T ⊗ 𝟙_ C)) := by
  match pre, hp with
  | x :: y :: z :: pre, hp =>
    simp only [List.length_cons] at hp
    have word : sweepWord D.T sl = (0, (D.T, false)) :: (gapWord D.T ++ gapsTail D.T sl) := rfl
    have e := hW.symm.trans word
    simp only [gapWord, List.cons_append, List.nil_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl, rfl, e⟩ := e
    have ih := blockOp_segmentsLines h sl e.symm (by omega) hY
    have cons : ∀ {x y z : SweepLetter C} {W pre post mid : List (SweepLetter C)}
        (e : W = pre ++ (mid ++ post))
        (e' : x :: y :: z :: W = (x :: y :: z :: pre) ++ (mid ++ post))
        (F : listObj sweepObj mid ⟶ listObj sweepObj mid),
        (castIso sweepObj e').hom ≫ blockOp sweepObj (x :: y :: z :: pre) F post ≫
            (castIso sweepObj e'.symm).hom =
          sweepObj x ◁ sweepObj y ◁ sweepObj z ◁ ((castIso sweepObj e).hom ≫
            blockOp sweepObj pre F post ≫ (castIso sweepObj e.symm).hom) := by
      intro x y z W pre post mid e e' F
      subst e
      simp [blockOp, listWhiskerLeft]
    have deep : ∀ {T Q U V : C} (f : T ⊗ Q ⟶ Q ⊗ T) (F : U ⟶ U) (L : T ⊗ U ⟶ V) (w : V ⟶ V),
        T ◁ F ≫ L = L ≫ w →
        Q ◁ T ◁ Q ◁ F ≫ Q ◁ (couponFront f U ≫ Q ◁ L) =
          Q ◁ (couponFront f U ≫ Q ◁ L) ≫ Q ◁ Q ◁ w := by
      intro T Q U V f F L w hF
      simp only [← MonoidalCategory.whiskerLeft_comp, couponFront, Category.assoc]
      rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
        associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp, hF]
    refine (congrArg (fun z => z ≫ _) (cons e.symm hW _)).trans ?_
    exact deep _ _ _ _ ih

/-- **A region of the sweep passes the closed gaps** to the morphism of `C_A` that its segments
carry it to. -/
theorem blockOp_gapsClose (h : m + (g + 2) + a = n) {pre post : List (SweepLetter C)}
    (hW : sweepWord D.T sl = pre ++ (regionWord D.T
      (fun k : Fin g => sl ⟨(k + 1) + a, by omega⟩) ++ post))
    (hp : pre.length = 5 * a + 6)
    {X : restBlock D (fun k : Fin g => ((sl ⟨(k + 1) + a, by omega⟩)ᘁ : C)) ⟶
      restBlock D fun k : Fin g => ((sl ⟨(k + 1) + a, by omega⟩)ᘁ : C)}
    {Y : regionStrands D (slotsObj fun k : Fin g =>
        pipeStrands D ((sl ⟨(k + 1) + a, by omega⟩)ᘁ : C)) ⟶
      regionStrands D (slotsObj fun k : Fin g =>
        pipeStrands D ((sl ⟨(k + 1) + a, by omega⟩)ᘁ : C))}
    (hY : X ≫ turnedFlip D _ = turnedFlip D _ ≫ Y)
    {f : slotsObj (fun j : Fin (g + 2) => pipeObject D ((sl ⟨j + a, by omega⟩)ᘁ : C)) ⟶
      slotsObj (fun j : Fin (g + 2) => pipeObject D ((sl ⟨j + a, by omega⟩)ᘁ : C))}
    (hZ : regionSegmentsOp D (fun j : Fin (g + 2) => ((sl ⟨j + a, by omega⟩)ᘁ : C)) Y ≫
        segmentsMap D _ = segmentsMap D _ ≫ f.1) :
    ((castIso sweepObj hW).hom ≫ blockOp sweepObj pre (regionOp D _ X) post ≫
        (castIso sweepObj hW.symm).hom) ≫ (D.Tᘁ : C) ◁ gapsClose D sl =
      (D.Tᘁ : C) ◁ gapsClose D sl ≫ (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁
        (windowOp a (g + 2) m h (fun s => pipeObject D ((sl s)ᘁ : C)) f).1 ▷
          (D.T ⊗ (D.T ⊗ 𝟙_ C)) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨m + (g + 1) + a, by omega⟩
  have key : ∀ {Q U V W : C} {B : U ⟶ U} {G : U ⟶ Q ⊗ (Q ⊗ V)} {w : V ⟶ V} {e : V ⟶ W}
      {f' : W ⟶ W}, B ≫ G = G ≫ Q ◁ Q ◁ w → w ≫ e = e ≫ f' →
      B ≫ G ≫ Q ◁ Q ◁ e = (G ≫ Q ◁ Q ◁ e) ≫ Q ◁ Q ◁ f' := fun h₁ h₂ => by
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, reassoc_of% h₁, h₂]
  rw [gapsClose_eq, MonoidalCategory.whiskerLeft_comp]
  refine key (blockOp_gapsLines sl h hW hp hY) ?_
  rw [← comp_whiskerRight_assoc, windowOp_segmentsMap D h (fun s => ((sl s)ᘁ : C)) hZ,
    comp_whiskerRight_assoc, Category.assoc, endRight_whiskerRight]

/-- **Regions of the sweep pass the closed row** to their morphisms of `C_A` on the windows of
pipes. -/
theorem blocksOp_rowClose : ∀ {r : ℕ} (a g m : Fin r → ℕ)
    (h : ∀ i, m i + (g i + 2) + a i = n) (pre post : Fin r → List (SweepLetter C))
    (hW : ∀ i, sweepWord D.T sl = pre i ++ (regionWord D.T
      (fun k : Fin (g i) => sl ⟨(k + 1) + a i, by have := h i; omega⟩) ++ post i))
    (_ : ∀ i, (pre i).length = 5 * a i + 6)
    (X : ∀ i, restBlock D (fun k : Fin (g i) =>
        ((sl ⟨(k + 1) + a i, by have := h i; omega⟩)ᘁ : C)) ⟶
      restBlock D fun k : Fin (g i) =>
        ((sl ⟨(k + 1) + a i, by have := h i; omega⟩)ᘁ : C))
    (Y : ∀ i, regionStrands D (slotsObj fun k : Fin (g i) =>
        pipeStrands D ((sl ⟨(k + 1) + a i, by have := h i; omega⟩)ᘁ : C)) ⟶
      regionStrands D (slotsObj fun k : Fin (g i) =>
        pipeStrands D ((sl ⟨(k + 1) + a i, by have := h i; omega⟩)ᘁ : C)))
    (_ : ∀ i, X i ≫ turnedFlip D _ = turnedFlip D _ ≫ Y i)
    (f : ∀ i, slotsObj (fun j : Fin (g i + 2) =>
        pipeObject D ((sl ⟨j + a i, by have := h i; omega⟩)ᘁ : C)) ⟶
      slotsObj (fun j : Fin (g i + 2) =>
        pipeObject D ((sl ⟨j + a i, by have := h i; omega⟩)ᘁ : C)))
    (_ : ∀ i, regionSegmentsOp D
        (fun j : Fin (g i + 2) => ((sl ⟨j + a i, by have := h i; omega⟩)ᘁ : C)) (Y i) ≫
        segmentsMap D _ = segmentsMap D _ ≫ (f i).1),
    sweepMap D.T sl ≫ blocksOp sweepObj (sweepWord D.T sl) pre _ post hW
        (fun i => regionOp D _ (X i)) ≫ (D.Tᘁ : C) ◁ gapsClose D sl =
      rowClose D sl ≫ (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁
        (windowsOp a (fun i => g i + 2) m h (fun s => pipeObject D ((sl s)ᘁ : C)) f).1 ▷
          (D.T ⊗ (D.T ⊗ 𝟙_ C)) := by
  intro r a g m h pre post hW hp X Y hY f hZ
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (sweepMap D.T sl ≫ ·) ?_
  induction r with
  | zero =>
    change 𝟙 _ ≫ _ = _ ≫ (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁
      (𝟙 (slotsObj fun s => pipeObject D ((sl s)ᘁ : C)).X) ▷ _
    rw [id_whiskerRight, MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerLeft_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  | succ r ih =>
    have next : ∀ {U V : C} {A B : U ⟶ U} {G : U ⟶ V} {F F' : V ⟶ V},
        A ≫ G = G ≫ F → B ≫ G = G ≫ F' → A ≫ B ≫ G = G ≫ F ≫ F' := fun h₁ h₂ => by
      rw [h₂, reassoc_of% h₁]
    have e := next (blockOp_gapsClose sl (h 0) (hW 0) (hp 0) (hY 0) (hZ 0))
      (ih (fun i => a i.succ) (fun i => g i.succ) (fun i => m i.succ) (fun i => h i.succ)
        (fun i => pre i.succ) (fun i => post i.succ) (fun i => hW i.succ) (fun i => hp i.succ)
        (fun i => X i.succ) (fun i => Y i.succ) (fun i => hY i.succ) (fun i => f i.succ)
        fun i => hZ i.succ)
    rw [blocksOp, windowsOp]
    simp only [comp_fst, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
    have assoc : ∀ {A B E F G H : C} (a : A ⟶ B) (b : B ⟶ E) (c : E ⟶ F) (d : F ⟶ G)
        (x : G ⟶ H), (a ≫ b ≫ c ≫ d) ≫ x = (a ≫ b ≫ c) ≫ d ≫ x := fun a b c d x => by simp
    exact (assoc _ _ _ _ _).trans e

/-- **An operator in the order of the sweep**, carried to the row at rest. -/
theorem conj_rowClose {Λ : listObj sweepObj (sweepWord D.T sl) ⟶
      listObj signedObj (rowWord D.T sl)} (hΛ : Λ ≫ sweepMap D.T sl = 𝟙 _)
    (B : listObj sweepObj (sweepWord D.T sl) ⟶ listObj sweepObj (sweepWord D.T sl)) :
    (sweepMap D.T sl ≫ B ≫ Λ) ≫ rowClose D sl =
      sweepMap D.T sl ≫ B ≫ (D.Tᘁ : C) ◁ gapsClose D sl := by
  have key : ∀ {U W Z : C} (s : U ⟶ W) (t : W ⟶ U) (B : W ⟶ W) (G : W ⟶ Z), t ≫ s = 𝟙 _ →
      (s ≫ B ≫ t) ≫ s ≫ G = s ≫ B ≫ G := fun s t B G h => by simp [reassoc_of% h]
  exact key _ _ _ _ hΛ

end FieldTheoryResults.Orbifold

end

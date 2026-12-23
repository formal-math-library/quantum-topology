/-
Planar loops of the exchanges of a letter with a pair of one of its colours.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.EffectPlanar
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.PairExchange
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Collide
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PairLoops

/-!
# Planar loops past a pair

Exchanges of a colour with itself, by the passage or by its flip, differ by planar loops, and so
do the two readings of a pair past a letter of one of its colours.

## Main definitions

* `Push.IsPassLike`: a passage, or an exchange of a colour with itself.

## Main results

* `Push.exists_exchangeCell_passLike`, `Push.exists_pairCarries_passLike`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (nest Layer tensorIso tensorHom compTensorLeft)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) {q : ℕ} {L : List PUnit.{u + 1}}

/-- An invertible cell cancelled on the left. -/
theorem eq_symm_trans {B : Type*} [Category B] {X Y Z : B} {e : X ≅ Y} {f : Y ≅ Z} {g : X ≅ Z}
    (h : e ≪≫ f = g) : f = e.symm ≪≫ g := by
  subst h
  simp

/-- The passage of two colours, or an exchange of a colour with itself. -/
abbrev IsPassLike {c d : Fin q}
    (p : Forest.Carries (Forest.shift (Forest.act D.mul q c)) (Forest.act D.mul q c)
      (Forest.act D.mul q d)) : Prop :=
  p = Forest.pass D.mul D.assoc D.braid q c d ∨ Forest.IsSelfPass D.mul D.braid D.assoc p

variable {D}
  (hb : BalancedPseudomonoid.BalanceLaw N.symmetric.syllepsis D.mul D.braid D.twist)
include hb

/-- An exchange of a colour with itself gives the cell of the passage up to a planar loop. -/
theorem exists_exchangeCell_passLike {c d : Fin q}
    {p : Forest.Carries (Forest.shift (Forest.act D.mul q c)) (Forest.act D.mul q c)
      (Forest.act D.mul q d)} (hp : IsPassLike D p) (cs : NestColouring q L) :
    ∃ z, IsOpenPlanar D (L := PUnit.unit :: PUnit.unit :: L) (c, d, cs) z ∧
      Forest.exchangeCell (i := D.unit) p cs =
        Forest.exchangeCell (Forest.pass D.mul D.assoc D.braid q c d) cs ≪≫ z := by
  rcases hp with rfl | hp
  · exact ⟨_, .refl _, (Iso.trans_refl _).symm⟩
  · cases hp with
    | self => exact ⟨_, .refl _, by simp [Forest.pass]⟩
    | flip =>
      obtain ⟨z, hz, e⟩ := exists_exchangeCell_flip hb c cs
      refine ⟨z.symm, hz.symm, ?_⟩
      have h : Forest.pass D.mul D.assoc D.braid q c c =
          Forest.passSelf D.mul D.assoc D.braid q c := by
        simp [Forest.pass]
      rw [h, e]
      simp

/-- The loop of an exchange of a colour with itself and the passage is planar. -/
theorem isOpenPlanar_stepLoop {c d : Fin q}
    {p : Forest.Carries (Forest.shift (Forest.act D.mul q c)) (Forest.act D.mul q c)
      (Forest.act D.mul q d)} (hp : IsPassLike D p) (cs : NestColouring q L) :
    IsOpenPlanar D (L := PUnit.unit :: PUnit.unit :: L) (c, d, cs)
      (Forest.stepLoop (tensorHom (𝟙 D.obj) (Forest.openForest D.mul D.unit q cs)) p
        (Forest.pass D.mul D.assoc D.braid q c d)) := by
  rcases hp with rfl | hp
  · simpa [Forest.stepLoop] using IsOpenPlanar.refl (D := D)
      (L := PUnit.unit :: PUnit.unit :: L) (c, d, cs)
  · cases hp with
    | self =>
      simpa [Forest.pass, Forest.stepLoop] using IsOpenPlanar.refl (D := D)
        (L := PUnit.unit :: PUnit.unit :: L) (c, c, cs)
    | flip =>
      obtain ⟨z, hz, e⟩ := exists_isOpenPlanar_selfLoop D hb c cs
      have h : Forest.pass D.mul D.assoc D.braid q c c =
          Forest.passSelf D.mul D.assoc D.braid q c := by
        simp [Forest.pass]
      refine (congrArg (IsOpenPlanar D _) (Iso.ext ?_)).mpr hz
      rw [Forest.stepLoop_hom, h, e, passSelf_flip_inv]
      rfl

/-- The loop of exchanges of one colour in place of passages is planar. -/
theorem isOpenPlanar_pairLoop {a b x : Fin q}
    {pa : Forest.Carries (Forest.shift (Forest.act D.mul q x)) (Forest.act D.mul q x)
      (Forest.act D.mul q a)}
    {pb : Forest.Carries (Forest.shift (Forest.act D.mul q x)) (Forest.act D.mul q x)
      (Forest.act D.mul q b)}
    (ha : IsPassLike D pa) (hb' : IsPassLike D pb) (cs : NestColouring q L) :
    IsOpenPlanar D (L := PUnit.unit :: PUnit.unit :: PUnit.unit :: L) (x, a, b, cs)
      (Forest.pairLoop (i := D.unit) (L := PUnit.unit :: L) (b, cs) (p := pa)
        (p' := Forest.pass D.mul D.assoc D.braid q x a)
        (Forest.stepLoop (tensorHom (𝟙 D.obj) (Forest.openForest D.mul D.unit q cs)) pb
          (Forest.pass D.mul D.assoc D.braid q x b))) := by
  obtain ⟨w, hw, ew⟩ := exists_exchangeCell_passLike hb ha
    (L := PUnit.unit :: L) (b, cs)
  let S₀ := Forest.exchangeCell (i := D.unit) (Forest.pass D.mul D.assoc D.braid q x a)
    (L := PUnit.unit :: L) (b, cs)
  have h₁ := IsOpenPlanar.scan (Layer.swap PUnit.unit PUnit.unit (PUnit.unit :: L))
    (c := ((a, x, b, cs) : NestColouring q (PUnit.unit :: PUnit.unit :: PUnit.unit :: L)))
    (col := ((x, a, b, cs) : NestColouring q (PUnit.unit :: PUnit.unit :: PUnit.unit :: L)))
    (S := S₀) rfl ((isOpenPlanar_stepLoop hb hb' cs).front a)
  refine (congrArg (IsOpenPlanar D _) ?_).mpr (hw.symm.trans h₁)
  simp only [Forest.pairLoop, ew, Iso.trans_symm, Iso.trans_assoc, S₀]
  rfl

omit hb in
/-- A lift by another carrying cell differs by the loop of the two. -/
theorem liftCellMap_eq_trans {r : ℕ} {L' : List PUnit.{u + 1}} {x : Fin q} {x' : Fin r}
    {g : nest (letterValue D) L ⟶ nest (letterValue D) L'} {c : NestColouring q L'}
    {cs : NestColouring r L} {E : Forest.slots D.obj r ⟶ Forest.slots D.obj q}
    (p p' : Forest.Carries (Forest.act D.mul r x') (Forest.act D.mul q x) E)
    (S : g ≫ Forest.openForest D.mul D.unit q c ≅ Forest.openForest D.mul D.unit r cs ≫ E) :
    Forest.liftCellMap x p S = Forest.liftCellMap x p' S ≪≫
      Forest.mapStep p' (Iso.refl (Forest.openForest D.mul D.unit r cs ≫ E)) ≪≫
        (Forest.mapStep p (Iso.refl (Forest.openForest D.mul D.unit r cs ≫ E))).symm := by
  simp only [Forest.liftCellMap, Forest.mapStep]
  generalize compTensorLeft D.obj g (Forest.openForest D.mul D.unit q c) = A
  generalize compTensorLeft D.obj (Forest.openForest D.mul D.unit r cs) E = C
  ext
  simp [Canon.SymmetricMonoidalBicategoryData.tensorIso_refl]

omit hb in
/-- A loop in front of a whiskered cell. -/
theorem whiskered_conj {B : Type*} [Bicategory B] {W W' Q : B} {g g₀ : W ⟶ W'} {O : W' ⟶ Q}
    {K : W ⟶ Q} (ι : g ≅ g₀) (ℓ : O ≅ O) (A : g₀ ≫ O ≅ K) (U : g ≫ O ≅ K) (z : K ≅ K)
    (hU : U = whiskerRightIso ι O ≪≫ A)
    (h : U ≪≫ z = whiskerRightIso ι O ≪≫ whiskerLeftIso g₀ ℓ ≪≫ A) :
    z = U.symm ≪≫ whiskerLeftIso g ℓ ≪≫ U := by
  rw [eq_symm_trans h, hU]
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  congr 1
  rw [whisker_exchange_assoc]

/-- A pair past a letter, with exchanges of one colour in place of passages, differs by a loop. -/
theorem exists_pairCarries_passLike {a b x : Fin q}
    {pa : Forest.Carries (Forest.shift (Forest.act D.mul q x)) (Forest.act D.mul q x)
      (Forest.act D.mul q a)}
    {pb : Forest.Carries (Forest.shift (Forest.act D.mul q x)) (Forest.act D.mul q x)
      (Forest.act D.mul q b)}
    (ha : IsPassLike D pa) (hb' : IsPassLike D pb) (cs : NestColouring q L) :
    ∃ z, IsEffectPlanar D (frontScanned ⟨q, .pair a b, cs⟩ x) z ∧
      ∀ {L' : List PUnit.{u + 1}} {g : nest (letterValue D) L ⟶ nest (letterValue D) L'}
        {c : NestColouring q L'} (S : g ≫ Forest.openForest D.mul D.unit q c ≅
          Forest.openForest D.mul D.unit q cs ≫ (Effect.pair a b).hom D),
        Forest.liftCellMap x (Forest.pairCarriesOf (D.unit ≫ D.comul) pa pb) S =
          Forest.liftCellMap x ((Effect.pair a b).carries D x) S ≪≫ z := by
  refine ⟨_, ?_, fun S => liftCellMap_eq_trans
    (Forest.pairCarriesOf (D.unit ≫ D.comul) pa pb) ((Effect.pair a b).carries D x) S⟩
  let C := Forest.pairCell (i := D.unit) (m := D.mul) (D.unit ≫ D.comul) a b cs
  let ι := tensorIso (Iso.refl (𝟙 D.obj)) (pairLayerIso D L)
  let ℓ := Forest.pairLoop (i := D.unit) (L := PUnit.unit :: L) (b, cs) (p := pa)
    (p' := Forest.pass D.mul D.assoc D.braid q x a)
    (Forest.stepLoop (tensorHom (𝟙 D.obj) (Forest.openForest D.mul D.unit q cs)) pb
      (Forest.pass D.mul D.assoc D.braid q x b))
  have hℓ : IsOpenPlanar D (L := PUnit.unit :: PUnit.unit :: PUnit.unit :: L) (x, a, b, cs) ℓ :=
    isOpenPlanar_pairLoop hb ha hb' cs
  let U := scanActCell D (Layer.cons PUnit.unit (.of (RibbonLayer.pair L)))
    ((x, a, b, cs) : NestColouring q (PUnit.unit :: PUnit.unit :: PUnit.unit :: L))
  let A := Forest.liftCellMap x ((Effect.pair a b).carries D x) (i := D.unit) (L := L)
    (L' := PUnit.unit :: PUnit.unit :: L) (cs := (a, b, cs)) (cs' := cs) C
  have hU : U = whiskerRightIso ι _ ≪≫ A := by
    simp only [U, A, C, ι, scanActCell, scanRibbonCell]
    exact liftCellMap_whiskerRight D (x := x) (pairLayerIso D L)
      ((Effect.pair a b).carries D x) C
  have h := liftCellMap_eq_trans (Forest.pairCarriesOf (D.unit ≫ D.comul) pa pb)
    ((Effect.pair a b).carries D x)
    (whiskerRightIso (pairLayerIso D L)
      (Forest.openForest D.mul D.unit q (L := PUnit.unit :: PUnit.unit :: L) (a, b, cs)) ≪≫ C)
  rw [liftCellMap_whiskerRight, Forest.liftPair_eq (i := D.unit) (cs := cs)
    (D.unit ≫ D.comul) pa (Forest.pass D.mul D.assoc D.braid q x a) pb
    (Forest.pass D.mul D.assoc D.braid q x b)] at h
  refine (congrArg (IsEffectPlanar D _) (whiskered_conj ι ℓ A U _ hU h.symm)).mpr ?_
  exact IsEffectPlanar.scan (Layer.cons PUnit.unit (.of (RibbonLayer.pair L)))
    (c := (x, a, b, cs)) (s := frontScanned ⟨q, .pair a b, cs⟩ x) (S := U) rfl hℓ

end BordismPresentation.Push

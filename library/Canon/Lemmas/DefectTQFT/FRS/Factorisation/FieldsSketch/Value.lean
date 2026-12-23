/-
The value of the sketch of two fields.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapSketch.Value
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.FieldsSketch.Windows

/-!
# The value of two fields

Over the four lines the sketch reads as the inverse braiding of `U` and `V` followed by the two
fields with the unit in the middle.

## Main results

* `DefectTQFT.FRS.readsAs_fieldsSketch`: the value.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj Set RibbonGraphB
open TangleB.RibbonCat (signedObj)
open DefectTQFT.FrobeniusNetwork

noncomputable section

universe v u

namespace DefectTQFT.FRS

/-- The lanes of the crossing below two fields. -/
def fieldsLanes : Lanes (2 + (1 + 1)) :=
  Lanes.crossLanes.mirror.juxtapose (centreLane.juxtapose centreLane)

/-- The ribbons in the lanes. -/
def fieldsTrack : Fin (2 + (1 + 1)) → FieldsRibbon :=
  ![(false, .right), (false, .left), (true, .left), (true, .right)]

/-- The places of the lanes at the two ends. -/
theorem fieldsLanes_ends :
    ((fieldsLanes.pos 0 0).2 < (fieldsLanes.pos 1 0).2 ∧
      (fieldsLanes.pos 1 0).2 < (fieldsLanes.pos 2 0).2 ∧
      (fieldsLanes.pos 2 0).2 < (fieldsLanes.pos 3 0).2) ∧
    ((fieldsLanes.pos 1 1).2 < (fieldsLanes.pos 0 1).2 ∧
      (fieldsLanes.pos 0 1).2 < (fieldsLanes.pos 2 1).2 ∧
      (fieldsLanes.pos 2 1).2 < (fieldsLanes.pos 3 1).2) := by
  obtain ⟨a0, a1, b0, b1⟩ := IsLaned.crossLanes_ends
  rw [show (0 : Fin (2 + (1 + 1))) = Fin.castAdd (1 + 1) 0 from rfl,
    show (1 : Fin (2 + (1 + 1))) = Fin.castAdd (1 + 1) 1 from rfl,
    show (2 : Fin (2 + (1 + 1))) = Fin.natAdd 2 (Fin.castAdd 1 0) from rfl,
    show (3 : Fin (2 + (1 + 1))) = Fin.natAdd 2 (Fin.natAdd 1 0) from rfl]
  simp only [fieldsLanes, Lanes.juxtapose, Lanes.mirror, Fin.addCases_left, Fin.addCases_right,
    centreLane_pos, a0, a1, b0, b1, Block.lHalf, Block.rHalf, Block.app_rect]
  norm_num

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (A : C) [FrobeniusObj A] {U V U' V' : C}
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ)

/-- The four lines below the caps. -/
theorem readsAs_fieldsCrossing (F : Feet) (f : (U ⊗ A) ⊗ V ⟶ A) (g : (U' ⊗ A) ⊗ V' ⟶ A) :
    (fieldsSketch A F f g).ReadsAs hθ (-3) (1 / 4)
      (w := [(V, true), (U, true), (U', true), (V', true)])
      (w' := [(U, true), (V, true), (U', true), (V', true)])
      ((α_ V U _).inv ≫ (β_ U V).inv ▷ (U' ⊗ (V' ⊗ 𝟙_ C)) ≫ (α_ U V _).hom :
        V ⊗ (U ⊗ (U' ⊗ (V' ⊗ 𝟙_ C))) ⟶ U ⊗ (V ⊗ (U' ⊗ (V' ⊗ 𝟙_ C)))) := by
  set S := fieldsSketch A F f g
  have h : S.IsWindow (-3) (1 / 4) :=
    isWindow_fieldsSketch A F f g (by simp [fieldsLevels]) (by simp [fieldsLevels]) (by norm_num)
  have key := GraphSketch.readsAs_of_laned (S := S) hθ h (T :=
      (RibbonDiagramB.crossingInv (.of (U, true)) (.of (V, true))).tensor
        ((RibbonDiagramB.id (.of (U', true))).tensor (RibbonDiagramB.id (.of (V', true)))))
    (by
      rintro ⟨s, c⟩ ⟨h1, h2⟩
      change _ < (c : CapCoupon).rect.2.1 at h1
      change (c : CapCoupon).rect.2.2 < _ at h2
      cases c <;> simp only [CapCoupon.rect] at h1 h2 <;> linarith)
    fieldsTrack (by decide : Function.Injective fieldsTrack)
    (by
      rintro ⟨s, r⟩ h1 -
      change (FieldsRibbon.levels (s, r)).1 < _ at h1
      cases s <;> cases r <;> simp only [FieldsRibbon.levels, CapRibbon.levels] at h1 <;>
        first
          | (exfalso; linarith)
          | exact ⟨0, rfl⟩
          | exact ⟨1, rfl⟩
          | exact ⟨2, rfl⟩
          | exact ⟨3, rfl⟩)
    (fun i => by
      show (fieldsTrack i).levels.1 < -3 ∧ 1 / 4 < (fieldsTrack i).levels.2
      fin_cases i <;> norm_num [fieldsTrack, FieldsRibbon.levels])
    (M := fieldsLanes)
    (col := Fin.addCases (motive := fun _ : Fin (2 + (1 + 1)) => C) ![V, U]
      (Fin.addCases (motive := fun _ : Fin (1 + 1) => C) (fun _ => U') fun _ => V'))
    ((IsLaned.crossingInv U V).tensor ((IsLaned.id_of U').tensor (IsLaned.id_of V')))
    (fun i => by fin_cases i <;> rfl) (rank := ![0, 1, 2, 3])
    (fun i j e => by fin_cases i <;> fin_cases j <;> simp at e ⊢)
    (Lanes.layered_juxtapose
      (Lanes.layered_mirror (Lanes.layered_crossLanes (by norm_num [Fin.natAdd, Fin.castAdd,
          Fin.castLE])))
      (Lanes.layered_juxtapose (Lanes.layered_one _ _) (Lanes.layered_one _ _)))
    (fun y hy i j hp hr => by
      change FieldsRibbon.place F (fieldsTrack i) y = FieldsRibbon.place F (fieldsTrack j) y at hp
      change (fieldsTrack i).depth y < (fieldsTrack j).depth y
      rcases le_or_gt y (-1) with hy1 | hy1
      · have hne : fieldsTrack i ≠ fieldsTrack j := fun e =>
          hr.ne (congrArg _ ((by decide : Function.Injective fieldsTrack) e))
        have hspan : ∀ k, y ∈ Icc (fieldsTrack k).levels.1 (fieldsTrack k).levels.2 := fun k => by
          fin_cases k <;> simp [fieldsTrack, FieldsRibbon.levels] <;> constructor <;>
            linarith [hy.1, hy.2]
        fin_cases i <;> fin_cases j <;> simp at hr <;> first
          | (exfalso; norm_num at hr; done)
          | exact FieldsRibbon.left_over_right F hy1 hp.symm
          | (exfalso
             refine hne (FieldsRibbon.apart F _ _ (hspan _) (hspan _) ?_ hp)
             simp [fieldsTrack, FieldsRibbon.depth, CapRibbon.depth]
             done)
          | exact absurd hp (FieldsRibbon.left_lt F hy1).1.ne
          | exact absurd hp (FieldsRibbon.left_lt F hy1).2.ne
      · exfalso
        rw [(FieldsRibbon.of_ge F _ hy1.le).1, (FieldsRibbon.of_ge F _ hy1.le).1,
          CapRibbon.place_of_le _ (le_trans hy.2 (by norm_num)),
          CapRibbon.place_of_le _ (le_trans hy.2 (by norm_num))] at hp
        fin_cases i <;> fin_cases j <;>
          simp [fieldsTrack, capHalf, capHalfStart, capPlace, CapRibbon.ends] at hp hr
        all_goals norm_num at hp)
    (fun i j hp => by
      obtain ⟨⟨m1, m2, m3⟩, -⟩ := fieldsLanes_ends
      change FieldsRibbon.place F (fieldsTrack i) (-3) <
        FieldsRibbon.place F (fieldsTrack j) (-3) at hp
      have := F.lt_u
      have := F.lt_u'
      have := F.lt_v'
      fin_cases i <;> fin_cases j <;> first
        | exact m1
        | exact m2
        | exact m3
        | exact m1.trans m2
        | exact m2.trans m3
        | exact (m1.trans m2).trans m3
        | (exfalso
           simp [fieldsTrack, FieldsRibbon.place, FieldsRibbon.shift, capHalf, capHalfStart,
             capPlace, CapRibbon.place_of_le _ (show (-3 : ℝ) ≤ 2 by norm_num), CapRibbon.ends,
             smoothStep_of_le (show (-2 : ℝ) < -1 by norm_num)
               (show (-3 : ℝ) ≤ -2 by norm_num)] at hp <;> linarith))
    (fun i j hp => by
      obtain ⟨-, m1, m2, m3⟩ := fieldsLanes_ends
      change FieldsRibbon.place F (fieldsTrack i) (1 / 4) <
        FieldsRibbon.place F (fieldsTrack j) (1 / 4) at hp
      rw [(FieldsRibbon.of_ge F _ (by norm_num)).1, (FieldsRibbon.of_ge F _ (by norm_num)).1,
        CapRibbon.place_of_le _ (by norm_num), CapRibbon.place_of_le _ (by norm_num)] at hp
      fin_cases i <;> fin_cases j <;> first
        | exact m1
        | exact m2
        | exact m3
        | exact m1.trans m2
        | exact m2.trans m3
        | exact (m1.trans m2).trans m3
        | (exfalso; norm_num [fieldsTrack, capHalf, capHalfStart, capPlace, CapRibbon.ends] at hp))
    [0, 1, 2, 3] [1, 0, 2, 3]
    (by
      show List.Pairwise (fun i j => FieldsRibbon.place F (fieldsTrack i) (-3) <
        FieldsRibbon.place F (fieldsTrack j) (-3)) _
      have := F.lt_u
      have := F.lt_u'
      have := F.lt_v'
      simp [fieldsTrack, FieldsRibbon.place, FieldsRibbon.shift, capHalf, capHalfStart, capPlace,
        CapRibbon.place_of_le _ (show (-3 : ℝ) ≤ 2 by norm_num), CapRibbon.ends,
        smoothStep_of_le (show (-2 : ℝ) < -1 by norm_num) (show (-3 : ℝ) ≤ -2 by norm_num)]
      norm_num
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> linarith)
    (by
      show List.Pairwise (fun i j => FieldsRibbon.place F (fieldsTrack i) (1 / 4) <
        FieldsRibbon.place F (fieldsTrack j) (1 / 4)) _
      simp only [(FieldsRibbon.of_ge F _ (show (-1 : ℝ) ≤ 1 / 4 by norm_num)).1,
        CapRibbon.place_of_le _ (show (1 / 4 : ℝ) ≤ 2 by norm_num)]
      simp [fieldsTrack, capHalf, capHalfStart, capPlace, CapRibbon.ends]
      norm_num)
    (fun i => by fin_cases i <;> simp) rfl rfl rfl rfl
  refine cast (congrArg (fun φ => S.ReadsAs hθ (-3) (1 / 4) φ) ?_) key
  refine Eq.symm ?_
  show _ = (tensorListIso signedObj [(V, true), (U, true), (U', true), (V', true)]).inv ≫ 𝟙 _ ≫
    (RibbonDiagramB.rowIso
      (((FreeMonoidalCategory.of (V, true)).tensor (.of (U, true))).tensor
        ((FreeMonoidalCategory.of (U', true)).tensor (.of (V', true))) :
          FreeMonoidalCategory (C × Bool))).hom ≫
      ((β_ U V).inv ⊗ₘ (𝟙 U' ⊗ₘ 𝟙 V') : (V ⊗ U) ⊗ (U' ⊗ V') ⟶ (U ⊗ V) ⊗ (U' ⊗ V')) ≫
      (RibbonDiagramB.rowIso
        (((FreeMonoidalCategory.of (U, true)).tensor (.of (V, true))).tensor
          ((FreeMonoidalCategory.of (U', true)).tensor (.of (V', true))) :
            FreeMonoidalCategory (C × Bool))).inv ≫ 𝟙 _ ≫
        (tensorListIso signedObj [(U, true), (V, true), (U', true), (V', true)]).hom
  obtain ⟨-, hi⟩ := tensorListIso_four V U U' V'
  obtain ⟨hh, -⟩ := tensorListIso_four U V U' V'
  rw [hi, hh]
  show _ = _ ≫ 𝟙 _ ≫ ((V ◁ 𝟙 (U ⊗ (U' ⊗ V')) ≫ (α_ V U (U' ⊗ V')).inv) ≫
      ((𝟙 _ ≫ (𝟙 V ⊗ₘ 𝟙 U)) ⊗ₘ (𝟙 _ ≫ (𝟙 U' ⊗ₘ 𝟙 V')))) ≫ _ ≫
    ((((𝟙 U ⊗ₘ 𝟙 V) ≫ 𝟙 _) ⊗ₘ ((𝟙 U' ⊗ₘ 𝟙 V') ≫ 𝟙 _)) ≫
      ((α_ U V (U' ⊗ V')).hom ≫ U ◁ 𝟙 (V ⊗ (U' ⊗ V')))) ≫ 𝟙 _ ≫ _
  monoidal

/-- **The sketch of two fields over four lines.** -/
theorem readsAs_fieldsSketch (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A) (F : Feet) (f : (U ⊗ A) ⊗ V ⟶ A)
    (g : (U' ⊗ A) ⊗ V' ⟶ A)
    (hf : f ▷ A ≫ μ[A] = ((BimoduleStructure.self A).induce false true U V).actRight ≫ f)
    (hg : g ▷ A ≫ μ[A] = ((BimoduleStructure.self A).induce false true U' V').actRight ≫ g) :
    (fieldsSketch A F f g).ReadsAs hθ (-3) 7
      (w := [(V, true), (U, true), (U', true), (V', true)]) (w' := [(A, true), (A, true)])
      ((α_ V U _).inv ≫ (((β_ U V).inv ≫ bareField A f) ⊗ₘ
          (U' ◁ (ρ_ V').hom ≫ bareField A g ≫ (ρ_ A).inv)) :
        V ⊗ (U ⊗ (U' ⊗ (V' ⊗ 𝟙_ C))) ⟶ A ⊗ (A ⊗ 𝟙_ C)) := by
  set S := fieldsSketch A F f g
  have hup := GraphSketch.ReadsAs.beside hθ (readsAs_capSketch A hθ hμΔ f hf)
    (readsAs_capSketch A hθ hμΔ g hg) (isShiftedCopy_fieldsSketch_false A F f g)
    (isShiftedCopy_fieldsSketch_true A F f g)
    (isWindow_fieldsSketch A F f g (a := 1 / 4) (b := 7) (by simp [fieldsLevels])
      (by simp [fieldsLevels]) (by norm_num))
    (fun r _ => by
      obtain ⟨s, r⟩ := r
      cases s
      exacts [Or.inl ⟨r, rfl⟩, Or.inr ⟨r, rfl⟩])
    (fun c _ => by
      obtain ⟨s, c⟩ := c
      cases s
      exacts [Or.inl ⟨c, rfl⟩, Or.inr ⟨c, rfl⟩])
  have hall := (readsAs_fieldsCrossing A hθ F f g).comp hθ hup
    (isWindow_fieldsSketch A F f g (by simp [fieldsLevels]) (by simp [fieldsLevels]) (by norm_num))
  refine cast (congrArg (fun φ => S.ReadsAs hθ (-3) 7 φ) ?_) hall
  show (((α_ V U _).inv ≫ (β_ U V).inv ▷ (U' ⊗ (V' ⊗ 𝟙_ C)) ≫ (α_ U V _).hom) ≫
    ((U ◁ ((V ◁ (λ_ (U' ⊗ (V' ⊗ 𝟙_ C))).inv) ≫ (α_ V (𝟙_ C) _).inv) ≫ (α_ U _ _).inv) ≫
      ((U ◁ (ρ_ V).hom ≫ bareField A f ≫ (ρ_ A).inv) ⊗ₘ
        (U' ◁ (ρ_ V').hom ≫ bareField A g ≫ (ρ_ A).inv)) ≫
      ((α_ A (𝟙_ C) (A ⊗ 𝟙_ C)).hom ≫ A ◁ (λ_ (A ⊗ 𝟙_ C)).hom)) :
        V ⊗ (U ⊗ (U' ⊗ (V' ⊗ 𝟙_ C))) ⟶ A ⊗ (A ⊗ 𝟙_ C)) = _
  rw [show ((β_ U V).inv ≫ bareField A f) ⊗ₘ (U' ◁ (ρ_ V').hom ≫ bareField A g ≫ (ρ_ A).inv) =
      (β_ U V).inv ▷ (U' ⊗ (V' ⊗ 𝟙_ C)) ≫
        (bareField A f ⊗ₘ (U' ◁ (ρ_ V').hom ≫ bareField A g ≫ (ρ_ A).inv)) by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]]
  monoidal

end DefectTQFT.FRS

end

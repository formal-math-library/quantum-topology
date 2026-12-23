import Canon.Lemmas.BordismPresentation.StringNet.Normal.FrameRim
import Canon.Lemmas.BordismPresentation.StringNet.Normal.WindowAlgebra

/-!
# The reading of a polygon from its frame

A value in the frame at a side, turned, is the reading of the polygon: the bottom of the frame
carries the block of the side, and the five stretches carry the blocks of the other sides.

## Main results

* `BordismPresentation.StringNets.frameStart_get`: the times of a frame.
* `BordismPresentation.StringNets.legsIn_block`, `legsIn_blocks`: where blocks are.
* `BordismPresentation.StringNets.IsSquareValue.faceValue`: the reading.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u t

variable {C : Type u} {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {η : ℝ}

/-- The legs over the line of a dart on the rim of the polygon shrunk by `η`. -/
noncomputable abbrev blockLegs (base : {b : F → D // ∀ f, M.face (b f) = f}) (η : ℝ)
    (W : D → List (ℝ × (C × Bool))) (d : D) : List (Leg C) :=
  (W d).map fun x => ⟨sideLinePoint base η d x.1, x.2⟩

theorem map_colour_blockLegs (W : D → List (ℝ × (C × Bool))) (L : List D) :
    (L.flatMap (blockLegs base η W)).map Leg.colour = L.flatMap fun d => (W d).map Prod.snd := by
  simp [List.map_flatMap, Function.comp_def]

/-- The times of the frame at a side. -/
theorem frameStart_get (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) {f : F}
    (j : Fin (_root_.StringNet.walk M (base.1 f)).length) :
    frameStart base η ((_root_.StringNet.walk M (base.1 f)).get j) =
        ((j : ℝ) + η / (1 - 2 * η)) / (_root_.StringNet.walk M (base.1 f)).length ∧
      frameEnd base η ((_root_.StringNet.walk M (base.1 f)).get j) =
        ((j : ℝ) + (1 - 3 * η) / (1 - 2 * η)) / (_root_.StringNet.walk M (base.1 f)).length ∧
      0 < frameStart base η ((_root_.StringNet.walk M (base.1 f)).get j) ∧
      frameStart base η ((_root_.StringNet.walk M (base.1 f)).get j) <
        frameEnd base η ((_root_.StringNet.walk M (base.1 f)).get j) ∧
      frameEnd base η ((_root_.StringNet.walk M (base.1 f)).get j) <
        ((j : ℝ) + 1) / (_root_.StringNet.walk M (base.1 f)).length ∧
      ((j : ℝ) + 1) / (_root_.StringNet.walk M (base.1 f)).length ≤ 1 := by
  obtain ⟨e₁, e₂⟩ := sideStart_get (base := base) j rfl
  obtain ⟨h0, h4⟩ := hη
  have hn : (0 : ℝ) < (_root_.StringNet.walk M (base.1 f)).length := by
    exact_mod_cast length_walk_pos (base := base) f
  have hd : 0 < 1 - 2 * η := by linarith
  have a : 0 < η / (1 - 2 * η) := div_pos h0 hd
  have b : η / (1 - 2 * η) < (1 - 3 * η) / (1 - 2 * η) :=
    div_lt_div_of_pos_right (by linarith) hd
  have c : (1 - 3 * η) / (1 - 2 * η) < 1 := (div_lt_one hd).2 (by linarith)
  have es : frameStart base η ((_root_.StringNet.walk M (base.1 f)).get j) =
      ((j : ℝ) + η / (1 - 2 * η)) / (_root_.StringNet.walk M (base.1 f)).length := by
    rw [frameStart, e₁, e₂]
    ring
  have ee : frameEnd base η ((_root_.StringNet.walk M (base.1 f)).get j) =
      ((j : ℝ) + (1 - 3 * η) / (1 - 2 * η)) / (_root_.StringNet.walk M (base.1 f)).length := by
    rw [frameEnd, e₁, e₂]
    ring
  refine ⟨es, ee, es ▸ div_pos (by positivity) hn, ?_, ?_, (div_le_one hn).2 ?_⟩
  · rw [es, ee]
    exact div_lt_div_of_pos_right (by linarith) hn
  · rw [ee]
    exact div_lt_div_of_pos_right (by linarith) hn
  · exact_mod_cast j.2

/-- The block of a side lies between the times of its frame. -/
theorem legsIn_block (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) {W : D → List (ℝ × (C × Bool))}
    (hW : ∀ d, ∀ x ∈ W d, x.1 ∈ Ioo (2 * η) (1 - 2 * η)) {f : F}
    (j : Fin (_root_.StringNet.walk M (base.1 f)).length) :
    LegsIn (Ioo (frameStart base η ((_root_.StringNet.walk M (base.1 f)).get j))
        (frameEnd base η ((_root_.StringNet.walk M (base.1 f)).get j)))
      (blockLegs base η W ((_root_.StringNet.walk M (base.1 f)).get j)) := by
  refine List.forall_mem_map.2 fun x hx => ?_
  obtain ⟨s, -, rfl, -, hp⟩ := atTime_sidePoint hη j (hW _ x hx)
  obtain ⟨e₁, e₂, -⟩ := frameStart_get (base := base) hη j
  have hn : (0 : ℝ) < (_root_.StringNet.walk M (base.1 f)).length := by
    exact_mod_cast length_walk_pos (base := base) f
  have hd : 0 < 1 - 2 * η := by linarith [hη.2]
  refine ⟨_, ⟨?_, ?_⟩, hp⟩
  · rw [e₁]
    exact div_lt_div_of_pos_right (add_lt_add_right
      (div_lt_div_of_pos_right (by linarith [(hW _ x hx).1]) hd) _) hn
  · rw [e₂]
    exact div_lt_div_of_pos_right (add_lt_add_right
      (div_lt_div_of_pos_right (by linarith [(hW _ x hx).2]) hd) _) hn

/-- The blocks of the sides of given places lie between the times of these places. -/
theorem legsIn_blocks (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) {W : D → List (ℝ × (C × Bool))}
    (hW : ∀ d, ∀ x ∈ W d, x.1 ∈ Ioo (2 * η) (1 - 2 * η)) {f : F} {R : Set ℝ} {l : List D}
    (hl : ∀ d ∈ l, ∃ j : Fin (_root_.StringNet.walk M (base.1 f)).length,
      (_root_.StringNet.walk M (base.1 f)).get j = d ∧
        Ioo ((j : ℝ) / (_root_.StringNet.walk M (base.1 f)).length)
          (((j : ℝ) + 1) / (_root_.StringNet.walk M (base.1 f)).length) ⊆ R) :
    LegsIn R (l.flatMap (blockLegs base η W)) := by
  intro x hx
  obtain ⟨d, hd, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨j, rfl, hR⟩ := hl d hd
  obtain ⟨t, ⟨t0, t1⟩, e⟩ := legsIn_block hη hW j x hx
  obtain ⟨e₁, -, -, -, e₅, -⟩ := frameStart_get (base := base) hη j
  refine ⟨t, hR ⟨lt_trans ?_ t0, t1.trans e₅⟩, e⟩
  rw [e₁]
  refine div_lt_div_of_pos_right (lt_add_of_pos_right _ (div_pos hη.1 (by linarith [hη.2]))) ?_
  exact_mod_cast length_walk_pos (base := base) f

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S} {h : ℂ → S}
  {κ : ℂ → ℂ} {θ : ℝ → ℝ} {s e s' e' : ℝ} {b r t l : List (C × Bool)}
  {c : 𝟙_ C ⟶ lineObj (b ++ (r ++ (t ++ l)))}

/-- **A value in a frame, turned, is the reading.** -/
theorem IsSquareValue.faceValue (hC : IsUnitCentral C) (G : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U h) (hκ : IsSquareChange κ) (hs : 0 < s) (he' : e' < 1)
    (hθ : StrictMonoOn θ (Icc 0 1)) (h0 : θ 0 = s) (h1 : θ (1 / 4) = e) (h2 : θ (1 / 2) = s')
    (h3 : θ (3 / 4) = e') (h4 : θ 1 = s + 1)
    (hrim : ∀ t ∈ Icc (0 : ℝ) 1, κ (rim t) = rim (if θ t < 1 then θ t else θ t - 1))
    (Z : IsSquareValue G.toGraphData (h ∘ κ) b r t l c) {A₁ Ab Ar At A₅ : List (Leg C)}
    (hA : ∀ L, HasLegs G.toGraphData h unitSquare L → IsRimList L →
      L = A₁ ++ (Ab ++ (Ar ++ (At ++ A₅))))
    (I₁ : LegsIn (Ico 0 s) A₁) (Ib : LegsIn (Ioo s e) Ab) (Ir : LegsIn (Ioo e s') Ar)
    (It : LegsIn (Ioo s' e') At) (I₅ : LegsIn (Ioo e' 1) A₅) :
    b = Ab.map Leg.colour ∧ r = Ar.map Leg.colour ∧ t = At.map Leg.colour ∧
      ∃ el : l = A₅.map Leg.colour ++ A₁.map Leg.colour,
        IsFaceValue G.toGraphData h (A₁.map Leg.colour ++ (b ++ (r ++ (t ++ A₅.map Leg.colour))))
          (linePairing.turn (b ++ (r ++ (t ++ A₅.map Leg.colour))) (A₁.map Leg.colour)
            (show b ++ (r ++ (t ++ l)) =
              (b ++ (r ++ (t ++ A₅.map Leg.colour))) ++ A₁.map Leg.colour by
                rw [el]; simp)
            rfl c) := by
  obtain ⟨Lb, Lr, Lt, Ll, H, rfl, rfl, rfl, rfl, hv⟩ := Z
  obtain ⟨lQ, lP, rfl, IQ, IP, Jb, Jr, Jt, hR⟩ :=
    exists_frame_split hs he' hθ h0 h1 h2 h3 h4 hrim H
  have w := hasValue_comp_reparam hC G hd hκ hv
  simp only [List.map_append] at w hR
  have v := hasValue_turn
    (U := Lb.map (moveLeg κ) ++ (Lr.map (moveLeg κ) ++ (Lt.map (moveLeg κ) ++ lQ.map (moveLeg κ))))
    (V := lP.map (moveLeg κ))
    (a := Lb.map Leg.colour ++ (Lr.map Leg.colour ++ (Lt.map Leg.colour ++ lQ.map Leg.colour)))
    (b := lP.map Leg.colour) (by simp [Function.comp_def]) (by simp [Function.comp_def])
    (x := c ≫ castLine (by simp))
    (hasValue_congr w (by simp) _ _ ((comp_castLine_heq _ _).trans
      ((comp_castLine_heq _ _).trans (comp_castLine_heq _ _).symm)))
  have HL := hasLegs_of_hasValue G hd v isPiece_unitSquare
  have ed := hA _ HL hR
  -- the five stretches
  have inc : ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ 1 → θ a < θ b := fun ha hab hb =>
    hθ ⟨ha, hab.le.trans hb⟩ ⟨ha.trans hab.le, hb⟩ hab
  have q₁ : s < e := h0 ▸ h1 ▸ inc le_rfl (by norm_num) (by norm_num)
  have q₂ : e < s' := h1 ▸ h2 ▸ inc (by norm_num) (by norm_num) (by norm_num)
  have q₃ : s' < e' := h2 ▸ h3 ▸ inc (by norm_num) (by norm_num) (by norm_num)
  have dis : ∀ {R R' : Set ℝ}, (∀ x ∈ R, ∀ y ∈ R', x < y) → Disjoint R R' :=
    fun h => disjoint_left.2 fun x hx hx' => lt_irrefl x (h x hx x hx')
  have sub : ∀ {a b : ℝ}, 0 ≤ a → b ≤ 1 → Ioo a b ⊆ Ico (0 : ℝ) 1 := fun ha hb x hx =>
    ⟨ha.trans hx.1.le, hx.2.trans_le hb⟩
  have s₁ : Ico 0 s ⊆ Ico (0 : ℝ) 1 := Ico_subset_Ico_right (by linarith)
  have s₂ : Ioo s e ⊆ Ico (0 : ℝ) 1 := sub hs.le (by linarith)
  have s₃ : Ioo e s' ⊆ Ico (0 : ℝ) 1 := sub (by linarith) (by linarith)
  have s₄ : Ioo s' e' ⊆ Ico (0 : ℝ) 1 := sub (by linarith) he'.le
  have s₅ : Ioo e' 1 ⊆ Ico (0 : ℝ) 1 := sub (by linarith) le_rfl
  obtain ⟨rfl, ed₂⟩ := append_split s₁ (union_subset s₂ (union_subset s₃ (union_subset s₄ s₅)))
    (dis fun x hx y hy => by
      simp only [mem_union, mem_Ioo, mem_Ico] at hx hy
      rcases hy with hy | hy | hy | hy <;> linarith) IP I₁
    (Jb.append (Jr.append (Jt.append IQ))) (Ib.append (Ir.append (It.append I₅))) ed
  obtain ⟨rfl, ed₃⟩ := append_split s₂ (union_subset s₃ (union_subset s₄ s₅))
    (dis fun x hx y hy => by
      simp only [mem_union, mem_Ioo] at hx hy
      rcases hy with hy | hy | hy <;> linarith) Jb Ib
    (Jr.append (Jt.append IQ)) (Ir.append (It.append I₅)) ed₂
  obtain ⟨rfl, ed₄⟩ := append_split s₃ (union_subset s₄ s₅)
    (dis fun x hx y hy => by
      simp only [mem_union, mem_Ioo] at hx hy
      rcases hy with hy | hy <;> linarith) Jr Ir (Jt.append IQ) (It.append I₅) ed₃
  obtain ⟨rfl, rfl⟩ := append_split s₄ s₅
    (dis fun x hx y hy => by linarith [(mem_Ioo.1 hx).2, (mem_Ioo.1 hy).1]) Jt It IQ I₅ ed₄
  refine ⟨by simp [Function.comp_def], by simp [Function.comp_def], by simp [Function.comp_def],
    by simp [Function.comp_def], _, hR, by simp [Function.comp_def], hasValue_congr v rfl _ _ ?_⟩
  exact (comp_castLine_heq _ _).trans ((turn_castLine_heq _ _ (by simp) rfl).trans
    (LetterPairing.turn_heq (by simp [Function.comp_def]) (by simp [Function.comp_def]) rfl
      _ _ _ _ HEq.rfl))

end BordismPresentation.StringNets

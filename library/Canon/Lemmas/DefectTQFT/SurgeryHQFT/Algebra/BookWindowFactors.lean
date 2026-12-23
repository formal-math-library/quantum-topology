/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookCutBackWindow
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookCutFlipWindow
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookFlipRules
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookWindowCoupons

/-!
# The programmes of a crossing with colours as factorisations of sweeps

When the local flips carry steps to steps, the programme of a crossing with colours carries the
sweep of the window before the crossing to that after it, and the programme run backwards the
other way.  The degrees that the windows ask for follow from the colours.

## Main results

* `DefectTQFT.BookCells.WindowLabels.saddles_factors`, `saddlesBack_factors`: the two saddles.
* `DefectTQFT.BookCells.WindowLabels.flips_factors`, `flipsBack_factors`: the other seven.
-/

open CategoryTheory MonoidalCategory TensorCat Autonomous DefectTQFT.NeutralBraiding
open DefectTQFT.BookCells.Run (Factors)

noncomputable section

universe w w' v u

namespace DefectTQFT.BookCells

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] (S : BraidedGCrossed k G C)

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- Two edges have the product of their degrees. -/
theorem component_path_pair {g h : G} {x y : C} (hx : S.grading.component g x)
    (hy : S.grading.component h y) : S.grading.component (g * h) (path [x, y]) :=
  S.grading.tensor_mem hx (component_path_singleton S hy)

variable {c : G → C} (hc : ∀ g, S.grading.component g (c g))

namespace WindowLabels

variable (L : WindowLabels G)

/-- The sweep between the saddles and the other flips. -/
def saddleRun {i j : C} (K : WindowCells S c L.toWindowEdges i j)
    (e₅ : Step S 1 [c L.aT] (faceObj c L.aT L.ac L.cT) [c L.ac, c L.cT])
    (e₆ : Step S 1 [c L.ce'] (faceObj c L.ce' L.cb L.be) [c L.cb, c L.be])
    (e₃ : Step S 1 [c L.ac, c L.cb] ((faceObj c L.ab L.ac L.cb)ᘁ : C) [c L.ab])
    (e₄ : Step S 1 [c L.Bb, c L.be] ((faceObj c L.Be L.Bb L.be)ᘁ : C) [c L.Be])
    (hi : S.grading.component 1 i) (hj : S.grading.component 1 j) :
    Run [c L.Bp, c L.pT] [c L.Bq, c L.qT] :=
  cutSaddleWindow S (component_path_singleton S (hc L.Ba)) (component_path_singleton S (hc L.ac))
    (component_path_singleton S (hc L.Bq))
    K.t₀.map (component_triangle hc L.tri₀).1 K.t₁.map e₅.map K.t₇.map K.slot'.map hj
    e₆.map (component_triangle hc L.tri_be).1 e₃.map (component_triangle hc L.tri_ac').2
    K.slot.map hi K.t₂.map (component_triangle hc L.tri₂).2 e₄.map
    (component_triangle hc L.tri_Be).2 K.t₈.map (component_triangle hc L.tri₈).1 K.t₉.map

variable {i j : C} (hi : S.grading.component 1 i) (hj : S.grading.component 1 j) (R : C)
  (K : WindowCells S c L.toWindowEdges i j)
  (e₅ : Step S 1 [c L.aT] (faceObj c L.aT L.ac L.cT) [c L.ac, c L.cT])
  (e₆ : Step S 1 [c L.ce'] (faceObj c L.ce' L.cb L.be) [c L.cb, c L.be])
  (e₃ : Step S 1 [c L.ac, c L.cb] ((faceObj c L.ab L.ac L.cb)ᘁ : C) [c L.ab])
  (e₄ : Step S 1 [c L.Bb, c L.be] ((faceObj c L.Be L.Bb L.be)ᘁ : C) [c L.Be])
  (δ : Step S 1 [c L.bT] ((faceObj c L.cT L.cb L.bT)ᘁ : C) [((c L.cb)ᘁ : C), c L.cT])
  (ω : Step S 1 [c L.Bb, ((c L.cb)ᘁ : C)] (faceObj c L.Bb L.Bc L.cb) [c L.Bc])
  (χ : Step S 1 [c L.ac] ((faceObj c L.ab L.ac L.cb)ᘁ : C) [c L.ab, ((c L.cb)ᘁ : C)])
  (γ : Step S 1 [((c L.cb)ᘁ : C), c L.ce'] (faceObj c L.ce' L.cb L.be) [c L.be])

/-- **The two saddles of a crossing with colours.** -/
theorem saddles_factors
    (hδ : TwoFactors ((NeutralBraiding.ofCrossed S).β _ (component_triangle hc L.tri₄).1
        ((faceObj c L.cT L.cb L.bT)ᘁ : C)).inv
      (before (.ofCrossed S) K.t₄.map (component_triangle hc L.tri₄).1 [c L.bT])
      (carry S (P := [c L.Bc]) K.t₅.map (component_path_singleton S (hc L.Bc)))
      (carry S (P := [c L.Bb]) δ.map (component_path_singleton S (hc L.Bb)))
      (before (.ofCrossed S) ω.map (component_triangle hc L.tri₄).1 [c L.cT]))
    (hγ : TwoFactors ((NeutralBraiding.ofCrossed S).β _ (component_triangle hc L.tri_ac').2
        (faceObj c L.ce' L.cb L.be)).inv
      (before (.ofCrossed S) χ.map (component_triangle hc L.tri_ac').2 [c L.ce'])
      (carry S (P := [c L.ab]) γ.map (component_path_singleton S (hc L.ab)))
      (carry S (P := [c L.ac]) e₆.map (component_path_singleton S (hc L.ac)))
      (before (.ofCrossed S) e₃.map (component_triangle hc L.tri_ac').2 [c L.be]))
    (hm₁ : TwoFactors (L.m₁ S hc) K.t₃.map
      (carry S (P := [c L.ab]) δ.map (component_path_singleton S (hc L.ab)))
      e₅.map (before (.ofCrossed S) χ.map (component_triangle hc L.tri_ac').2 [c L.cT]))
    (hm₀ : TwoFactors (L.m₀ S hc)
      (before (.ofCrossed S) ω.map (component_triangle hc L.tri₄).1 [c L.ce']) K.t₆.map
      (carry S (P := [c L.Bb]) γ.map (component_path_singleton S (hc L.Bb))) e₄.map) :
    Factors (L.toWindowEdges.run S hc K hi hj) (L.saddleRun S hc K e₅ e₆ e₃ e₄ hi hj)
      (saddleProgramme (.ofCrossed S) (L.m₀ S hc) (L.m₁ S hc) hi
        (component_triangle hc L.tri₂).2 (component_triangle hc L.tri₄).1
        (component_triangle hc L.tri_ac').2 R) := by
  have hb : S.grading.component L.cb⁻¹ ((c L.cb)ᘁ : C) :=
    S.grading.of_exactPairing_right (c L.cb) _ (hc L.cb)
  refine saddleProgramme_factors S (ga := L.Ba) (gb := L.Bb) (gc := L.Bc) (gq := L.Bq)
    (gac := L.ac) (gab := L.ab) (gab' := L.ab') (gBaab' := L.Ba * L.ab')
    (gab'cb := L.ab' * L.cb⁻¹) (gabcb := L.ab * L.cb⁻¹) (gBbcb := L.Bb * L.cb⁻¹)
    (gBaab'cb := L.Ba * (L.ab' * L.cb⁻¹)) (z₂ := 1) (zᵢ := L.ab * L.ab'⁻¹) (zω := 1) (zχ := 1)
    _ (hc L.Ba) (component_path_singleton S (hc L.Bb)) _ _ _
    (component_path_singleton S (hc L.ab)) (component_path_singleton S (hc L.ab'))
    (component_path_pair S (hc L.Ba) (hc L.ab')) (component_path_pair S (hc L.ab') hb)
    (component_path_pair S (hc L.ab) hb) (component_path_pair S (hc L.Bb) hb)
    (S.grading.tensor_mem (hc L.Ba) (component_path_pair S (hc L.ab') hb))
    K.t₂.mem K.slot.mem ω.mem χ.mem ?_ ?_ rfl rfl ?_ ?_ ?_ ?_
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ δ.map ω.map _ χ.map γ.map _ _ _ _ _
    (component_triangle hc L.tri_Be).2 _ _ hδ hγ hm₁ hm₀ R <;>
  first | (simp [L.tri₂, L.tri_ac', mul_assoc]; done) | simp [L.tri₄]

/-- **The two saddles undone, with colours.** -/
theorem saddlesBack_factors
    (hδ : TwoFactors ((NeutralBraiding.ofCrossed S).β _ (component_triangle hc L.tri₄).1
        ((faceObj c L.cT L.cb L.bT)ᘁ : C)).hom
      (carry S (P := [c L.Bb]) δ.map (component_path_singleton S (hc L.Bb)))
      (before (.ofCrossed S) ω.map (component_triangle hc L.tri₄).1 [c L.cT])
      (before (.ofCrossed S) K.t₄.map (component_triangle hc L.tri₄).1 [c L.bT])
      (carry S (P := [c L.Bc]) K.t₅.map (component_path_singleton S (hc L.Bc))))
    (hγ : TwoFactors ((NeutralBraiding.ofCrossed S).β _ (component_triangle hc L.tri_ac').2
        (faceObj c L.ce' L.cb L.be)).hom
      (carry S (P := [c L.ac]) e₆.map (component_path_singleton S (hc L.ac)))
      (before (.ofCrossed S) e₃.map (component_triangle hc L.tri_ac').2 [c L.be])
      (before (.ofCrossed S) χ.map (component_triangle hc L.tri_ac').2 [c L.ce'])
      (carry S (P := [c L.ab]) γ.map (component_path_singleton S (hc L.ab))))
    (hn₁ : TwoFactors (L.n₁ S hc)
      e₅.map (before (.ofCrossed S) χ.map (component_triangle hc L.tri_ac').2 [c L.cT])
      K.t₃.map (carry S (P := [c L.ab]) δ.map (component_path_singleton S (hc L.ab))))
    (hn₀ : TwoFactors (L.n₀ S hc)
      (carry S (P := [c L.Bb]) γ.map (component_path_singleton S (hc L.Bb))) e₄.map
      (before (.ofCrossed S) ω.map (component_triangle hc L.tri₄).1 [c L.ce']) K.t₆.map) :
    Factors (L.saddleRun S hc K e₅ e₆ e₃ e₄ hi hj) (L.toWindowEdges.run S hc K hi hj)
      (saddleProgrammeBack (.ofCrossed S) (L.n₀ S hc) (L.n₁ S hc) hi
        (component_triangle hc L.tri₂).2 (component_triangle hc L.tri₄).1
        (component_triangle hc L.tri_ac').2 R) := by
  have hb : S.grading.component L.cb⁻¹ ((c L.cb)ᘁ : C) :=
    S.grading.of_exactPairing_right (c L.cb) _ (hc L.cb)
  refine saddleProgrammeBack_factors S (ga := L.Ba) (gb := L.Bb) (gc := L.Bc) (gq := L.Bq)
    (gac := L.ac) (gab := L.ab) (gab' := L.ab') (gBaab' := L.Ba * L.ab')
    (gab'cb := L.ab' * L.cb⁻¹) (gabcb := L.ab * L.cb⁻¹) (gBbcb := L.Bb * L.cb⁻¹)
    (gBaab'cb := L.Ba * (L.ab' * L.cb⁻¹)) (z₂ := 1) (zᵢ := L.ab * L.ab'⁻¹) (zω := 1) (zχ := 1)
    _ (hc L.Ba) (component_path_singleton S (hc L.Bb)) _ _ _
    (component_path_singleton S (hc L.ab)) (component_path_singleton S (hc L.ab'))
    (component_path_pair S (hc L.Ba) (hc L.ab')) (component_path_pair S (hc L.ab') hb)
    (component_path_pair S (hc L.ab) hb) (component_path_pair S (hc L.Bb) hb)
    (S.grading.tensor_mem (hc L.Ba) (component_path_pair S (hc L.ab') hb))
    K.t₂.mem K.slot.mem ω.mem χ.mem ?_ ?_ rfl rfl ?_ ?_ ?_ ?_
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ δ.map ω.map _ χ.map γ.map _ _ _ _ _
    (component_triangle hc L.tri_Be).2 _ _ hδ hγ hn₁ hn₀ R <;>
  first | (simp [L.tri₂, L.tri_ac', mul_assoc]; done) | simp [L.tri₄]

/-- The steps after the seven flips, those of the two slits and two others as before. -/
def nextCells (t₀ : Step S 1 [c L.Bp] (faceObj c L.Bp L.Bn L.cp) [c L.Bn, c L.cp])
    (t₁ : Step S 1 [c L.cp, c L.pT] ((faceObj c L.cT L.cp L.pT)ᘁ : C) [c L.cT])
    (t₂ : Step S 1 [c L.Bn, c L.ce'] ((faceObj c L.En L.Bn L.ce')ᘁ : C) [c L.En])
    (t₄ : Step S 1 [c L.En] (faceObj c L.En L.Ba L.ae) [c L.Ba, c L.ae])
    (t₅ : Step S 1 [c L.ae, c L.eT] ((faceObj c L.aN L.ae L.eT)ᘁ : C) [c L.aN])
    (t₇ : Step S 1 [c L.aN] (faceObj c L.aN L.ab L.bN) [c L.ab, c L.bN])
    (t₈ : Step S 1 [c L.Bb] (faceObj c L.Bb L.Bq L.qb) [c L.Bq, c L.qb])
    (t₉ : Step S 1 [c L.qb, c L.bN] ((faceObj c L.qT L.qb L.bN)ᘁ : C) [c L.qT]) :
    WindowCells S c L.next j i :=
  ⟨t₀, t₁, t₂, K.t₇, t₄, t₅, K.t₂, t₇, t₈, t₉, K.slot', K.slot⟩

variable (f₅ : Step S 1 [c L.ap] (faceObj c L.ap L.ac L.cp) [c L.ac, c L.cp])
  (f₁ : Step S 1 [c L.cp, c L.pT] ((faceObj c L.cT L.cp L.pT)ᘁ : C) [c L.cT])
  (p₈ : Step S 1 [c L.Bb] (faceObj c L.Bb L.Bq L.qb) [c L.Bq, c L.qb])
  (p₄ : Step S 1 [c L.qb, c L.be] ((faceObj c L.qe L.qb L.be)ᘁ : C) [c L.qe])
  (q₃ : Step S 1 [c L.ac, c L.ce'] ((faceObj c L.ae L.ac L.ce')ᘁ : C) [c L.ae])
  (q₆ : Step S 1 [c L.ae] (faceObj c L.ae L.ab L.be) [c L.ab, c L.be])
  (r₄ : Step S 1 [c L.be, c L.eT] ((faceObj c L.bN L.be L.eT)ᘁ : C) [c L.bN])
  (r₉ : Step S 1 [c L.qb, c L.bN] ((faceObj c L.qT L.qb L.bN)ᘁ : C) [c L.qT])
  (s₄ : Step S 1 [c L.ae, c L.eT] ((faceObj c L.aN L.ae L.eT)ᘁ : C) [c L.aN])
  (s₆ : Step S 1 [c L.aN] (faceObj c L.aN L.ab L.bN) [c L.ab, c L.bN])
  (t₅ : Step S 1 [c L.Bp] (faceObj c L.Bp L.Bn L.cp) [c L.Bn, c L.cp])
  (t₀ : Step S 1 [c L.Bn] (faceObj c L.Bn L.Ba L.ac) [c L.Ba, c L.ac])
  (u₀ : Step S 1 [c L.Bn, c L.ce'] ((faceObj c L.En L.Bn L.ce')ᘁ : C) [c L.En])
  (u₃ : Step S 1 [c L.En] (faceObj c L.En L.Ba L.ae) [c L.Ba, c L.ae])

/-- **The other seven flips of a crossing with colours.** -/
theorem flips_factors
    (hm₂ : TwoFactors (L.m₂ S hc) K.t₁.map e₅.map
      (before (.ofCrossed S) f₅.map (component_triangle hc L.tri_cp).1 [c L.pT])
      (carry S (P := [c L.ac]) f₁.map (component_path_singleton S (hc L.ac))))
    (hm₃ : TwoFactors (L.m₃ S hc) e₄.map K.t₈.map
      (before (.ofCrossed S) p₈.map (component_triangle hc L.tri_qb).1 [c L.be])
      (carry S (P := [c L.Bq]) p₄.map (component_path_singleton S (hc L.Bq))))
    (hm₄ : TwoFactors (L.m₄ S hc)
      (carry S (P := [c L.ac]) e₆.map (component_path_singleton S (hc L.ac)))
      (before (.ofCrossed S) e₃.map (component_triangle hc L.tri_ac').2 [c L.be]) q₃.map q₆.map)
    (hm₅ : TwoFactors (L.m₅ S hc)
      (before (.ofCrossed S) p₄.map (component_triangle hc L.tri_qb').2 [c L.eT]) K.t₉.map
      (carry S (P := [c L.qb]) r₄.map (component_path_singleton S (hc L.qb))) r₉.map)
    (hm₆ : TwoFactors (L.m₆ S hc)
      (before (.ofCrossed S) q₆.map (component_triangle hc L.tri_ae).1 [c L.eT])
      (carry S (P := [c L.ab]) r₄.map (component_path_singleton S (hc L.ab))) s₄.map s₆.map)
    (hm₇ : TwoFactors (L.m₇ S hc) K.t₀.map
      (carry S (P := [c L.Ba]) f₅.map (component_path_singleton S (hc L.Ba))) t₅.map
      (before (.ofCrossed S) t₀.map
        (component_triangle hc L.tri_Bn).1 [c L.cp]))
    (hm₈ : TwoFactors (L.m₈ S hc)
      (before (.ofCrossed S) t₀.map
        (component_triangle hc L.tri_Bn).1 [c L.ce'])
      (carry S (P := [c L.Ba]) q₃.map (component_path_singleton S (hc L.Ba))) u₀.map u₃.map) :
    Factors (L.saddleRun S hc K e₅ e₆ e₃ e₄ hi hj)
      (L.next.run S hc (L.nextCells S K t₅ f₁ u₀ u₃ s₄ s₆ p₈ r₉) hj hi)
      (flipProgramme (.ofCrossed S) (L.m₂ S hc) (L.m₃ S hc) (L.m₄ S hc) (L.m₅ S hc)
        (L.m₆ S hc) (L.m₇ S hc) (L.m₈ S hc) hi (component_triangle hc L.tri₂).2
        (component_triangle hc L.tri_qb).1
        (component_triangle hc L.tri_Bn).1 R) := by
  refine flipProgramme_factors S (ga := L.Ba) (gb := L.Bb) (gn := L.Bn) (gq := L.Bq)
    (gqb := L.qb) (gac := L.ac) (gab := L.ab) (gab' := L.ab') (gBaab' := L.Ba * L.ab')
    (gBaac := L.Ba * L.ac) (gBqqb := L.Bq * L.qb) (z₂ := 1) (zᵢ := L.ab * L.ab'⁻¹) (z₀ := 1)
    (z₈ := 1) _ (hc L.Ba) (component_path_singleton S (hc L.Bb))
    (component_path_singleton S (hc L.Bn)) _ (hc L.Bq) (component_path_singleton S (hc L.qb)) _
    (component_path_singleton S (hc L.ab)) (component_path_singleton S (hc L.ab'))
    (component_path_pair S (hc L.Ba) (hc L.ab')) (component_path_pair S (hc L.Ba) (hc L.ac))
    (component_path_pair S (hc L.Bq) (hc L.qb)) K.t₂.mem K.slot.mem t₀.mem p₈.mem ?_ ?_ ?_ ?_
    rfl rfl rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f₅.map (component_triangle hc L.tri_cp).1
    f₁.map p₈.map _ p₄.map (component_triangle hc L.tri_qb').2 q₃.map
    (component_triangle hc L.tri_ae').2 q₆.map
    (component_triangle hc L.tri_ae).1 r₄.map r₉.map
    s₄.map s₆.map t₅.map (component_triangle hc L.tri_Bp).1 t₀.map _ u₀.map
    (component_triangle hc L.tri_En).2 u₃.map
    (component_triangle hc L.tri_En').1 _ _ _ _ _ _ _ hm₂ hm₃ hm₄
    hm₅ hm₆ hm₇ hm₈ R <;>
  first | (simp [L.tri₂, L.tri_Bn, mul_assoc]; done) | simp [L.tri_qb]

/-- **The other seven flips undone, with colours.** -/
theorem flipsBack_factors
    (hn₂ : TwoFactors (L.n₂ S hc)
      (before (.ofCrossed S) f₅.map (component_triangle hc L.tri_cp).1 [c L.pT])
      (carry S (P := [c L.ac]) f₁.map (component_path_singleton S (hc L.ac)))
      K.t₁.map
      e₅.map)
    (hn₃ : TwoFactors (L.n₃ S hc)
      (before (.ofCrossed S) p₈.map (component_triangle hc L.tri_qb).1 [c L.be])
      (carry S (P := [c L.Bq]) p₄.map (component_path_singleton S (hc L.Bq)))
      e₄.map
      K.t₈.map)
    (hn₄ : TwoFactors (L.n₄ S hc)
      q₃.map
      q₆.map
      (carry S (P := [c L.ac]) e₆.map (component_path_singleton S (hc L.ac)))
      (before (.ofCrossed S) e₃.map (component_triangle hc L.tri_ac').2 [c L.be]))
    (hn₅ : TwoFactors (L.n₅ S hc)
      (carry S (P := [c L.qb]) r₄.map (component_path_singleton S (hc L.qb)))
      r₉.map
      (before (.ofCrossed S) p₄.map (component_triangle hc L.tri_qb').2 [c L.eT])
      K.t₉.map)
    (hn₆ : TwoFactors (L.n₆ S hc)
      s₄.map
      s₆.map
      (before (.ofCrossed S) q₆.map (component_triangle hc L.tri_ae).1 [c L.eT])
      (carry S (P := [c L.ab]) r₄.map (component_path_singleton S (hc L.ab))))
    (hn₇ : TwoFactors (L.n₇ S hc)
      t₅.map
      (before (.ofCrossed S) t₀.map
        (component_triangle hc L.tri_Bn).1 [c L.cp])
      K.t₀.map
      (carry S (P := [c L.Ba]) f₅.map (component_path_singleton S (hc L.Ba))))
    (hn₈ : TwoFactors (L.n₈ S hc)
      u₀.map
      u₃.map
      (before (.ofCrossed S) t₀.map
        (component_triangle hc L.tri_Bn).1 [c L.ce'])
      (carry S (P := [c L.Ba]) q₃.map (component_path_singleton S (hc L.Ba)))) :
    Factors (L.next.run S hc (L.nextCells S K t₅ f₁ u₀ u₃ s₄ s₆ p₈ r₉) hj hi)
      (L.saddleRun S hc K e₅ e₆ e₃ e₄ hi hj)
      (flipProgrammeBack (.ofCrossed S) (L.n₂ S hc) (L.n₃ S hc) (L.n₄ S hc) (L.n₅ S hc)
        (L.n₆ S hc) (L.n₇ S hc) (L.n₈ S hc) hi (component_triangle hc L.tri₂).2
        (component_triangle hc L.tri_qb).1
        (component_triangle hc L.tri_Bn).1 R) := by
  refine flipProgrammeBack_factors S (ga := L.Ba) (gb := L.Bb) (gn := L.Bn) (gq := L.Bq)
    (gqb := L.qb) (gac := L.ac) (gab := L.ab) (gab' := L.ab') (gBaab' := L.Ba * L.ab')
    (gBaac := L.Ba * L.ac) (gBqqb := L.Bq * L.qb) (z₂ := 1) (zᵢ := L.ab * L.ab'⁻¹) (z₀ := 1)
    (z₈ := 1) _ (hc L.Ba) (component_path_singleton S (hc L.Bb))
    (component_path_singleton S (hc L.Bn)) _ (hc L.Bq) (component_path_singleton S (hc L.qb)) _
    (component_path_singleton S (hc L.ab)) (component_path_singleton S (hc L.ab'))
    (component_path_pair S (hc L.Ba) (hc L.ab')) (component_path_pair S (hc L.Ba) (hc L.ac))
    (component_path_pair S (hc L.Bq) (hc L.qb)) K.t₂.mem K.slot.mem t₀.mem p₈.mem ?_ ?_ ?_ ?_
    rfl rfl rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f₅.map (component_triangle hc L.tri_cp).1
    f₁.map p₈.map _ p₄.map (component_triangle hc L.tri_qb').2 q₃.map
    (component_triangle hc L.tri_ae').2 q₆.map
    (component_triangle hc L.tri_ae).1 r₄.map r₉.map
    s₄.map s₆.map t₅.map (component_triangle hc L.tri_Bp).1 t₀.map _ u₀.map
    (component_triangle hc L.tri_En).2 u₃.map
    (component_triangle hc L.tri_En').1 _ _ _ _ _ _ _ hn₂ hn₃ hn₄
    hn₅ hn₆ hn₇ hn₈ R <;>
  first | (simp [L.tri₂, L.tri_Bn, mul_assoc]; done) | simp [L.tri_qb]

end WindowLabels

end DefectTQFT.BookCells

end

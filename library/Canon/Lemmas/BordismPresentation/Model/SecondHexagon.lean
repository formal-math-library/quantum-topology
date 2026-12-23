/-
The second hexagon law of the circle.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.BordismPresentation.Model.Hexagon
import Canon.Lemmas.BordismPresentation.Model.SecondHexagonNormal

/-!
# The second hexagon law of the circle

The rotation `z ↦ -z` of the plane, with the three points numbered backwards, exchanges the
models of the two trees and carries the paths of the first hexagon to those of the second: the
point which passes above becomes the one which passes below.  So the second law needs no new
estimate, only the motion inverse to regrouping.

## Main definitions

* `BordismPresentation.Model.mirrorPath c`: the paths `c` rotated and numbered backwards.

## Main results

* `BordismPresentation.Motion.IsMotion.exists_inverse`: the inverse of a motion is a motion.
* `BordismPresentation.Model.secondHexagonLaw_circle`: the second hexagon law.
-/

open CategoryTheory Bicategory
open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat
open BordismPresentation.Motion
open scoped ContDiff

noncomputable section

namespace BordismPresentation

namespace Motion

/-- **The inverse of a motion is a motion** along the paths run backwards. -/
theorem IsMotion.exists_inverse {ι : Type*} {a R : ℝ} {c : ι → ℝ → ℂ} {F : ℂ → ℂ}
    (h : IsMotion a R c F) :
    ∃ G, IsMotion a R (fun i s => c i (1 - s)) G ∧ ∀ z, G (F z) = z := by
  obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, h0, h1, hfix, hd⟩ := h
  have hb : ∀ z, R ≤ ‖z‖ → Ψ (1, z) = z := fun z hz => by
    conv_lhs => rw [← hfix 1 z hz]
    exact (hinv 1 z).1
  refine ⟨fun z => Ψ (1, z), ⟨fun p => Φ (1 - p.1, Ψ (1, p.2)),
    fun p => Φ (1, Ψ (1 - p.1, p.2)),
    hΦ.comp ((contDiff_const.sub contDiff_fst).prodMk
      (hΨ.comp (contDiff_const.prodMk contDiff_snd))),
    hΦ.comp (contDiff_const.prodMk
      (hΨ.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd))),
    fun s z => ⟨by simp only [(hinv _ _).1, (hinv 1 z).2],
      by simp only [(hinv _ _).1, (hinv _ z).2]⟩,
    fun z => by simp only [sub_zero, (hinv 1 z).2],
    fun z => by simp only [sub_self, h0],
    fun s z hz => by simp only [hb z hz, hfix _ z hz], fun i s v hv => ?_⟩,
    fun z => by simp only [← h1 z, (hinv 1 z).1]⟩
  simp only [sub_zero]
  rw [← hd i 1 v hv, (hinv 1 _).1]
  exact hd i _ v hv

end Motion

namespace Model

/-- The paths `c` rotated by `z ↦ -z` and numbered backwards. -/
def mirrorPath (c : Fin 3 → ℝ → ℂ) (i : Fin 3) (s : ℝ) : ℂ := -c i.rev s

/-- Rotated paths are concatenated as the paths are. -/
theorem concat_mirrorPath (c c' : Fin 3 → ℝ → ℂ) :
    concat (mirrorPath c) (mirrorPath c') = mirrorPath (concat c c') := by
  funext i s
  simp only [concat, mirrorPath]
  ring

/-- Regrouping run backwards is regrouping rotated. -/
theorem regroupPath_one_sub :
    (fun i s => regroupPath i (1 - s)) = mirrorPath regroupPath := by
  funext i s
  simp only [mirrorPath, regroupPath, regroupLine, Real.smoothTransition_one_sub]
  fin_cases i <;> simp [leftCentres, rightCentres] <;> ring

/-- The first side of the hexagon rotated. -/
theorem concat_mirror_regroup_middle :
    concat (concat (mirrorPath regroupPath) (mirrorPath middlePath))
        (fun i => mirrorPath regroupPath (cycleIndex i.rev).rev) =
      mirrorPath hexagonLeftPath := by
  rw [show (fun i : Fin 3 => mirrorPath regroupPath (cycleIndex i.rev).rev) =
      mirrorPath fun i => regroupPath (cycleIndex i) by
    funext i s
    simp [mirrorPath]]
  rw [concat_mirrorPath, concat_mirrorPath]
  rfl

/-- The second side of the hexagon rotated. -/
theorem concat_mirror_leg_regroup :
    concat (concat rightLegPath fun i => mirrorPath regroupPath (swapIndex i.rev).rev)
        (fun i => leftLegPath (swapIndex i.rev).rev) =
      mirrorPath hexagonRightPath := by
  have hl : rightLegPath = mirrorPath leftLegPath := by
    funext i s
    fin_cases i <;> simp [mirrorPath, leftLegPath, rightLegPath] <;> ring
  have hr : (fun i : Fin 3 => leftLegPath (swapIndex i.rev).rev) =
      mirrorPath fun i => rightLegPath (swapIndex i) := by
    funext i s
    fin_cases i <;> simp [mirrorPath, leftLegPath, rightLegPath, swapIndex] <;> ring
  rw [hl, hr, show (fun i : Fin 3 => mirrorPath regroupPath (swapIndex i.rev).rev) =
      mirrorPath fun i => regroupPath (swapIndex i) by
    funext i s
    simp [mirrorPath]]
  rw [concat_mirrorPath, concat_mirrorPath]
  rfl

/-- The rotated trees: the centres of one are those of the other. -/
theorem mirror_centres (i : Fin 3) :
    (rightCentres i : ℂ) = -(leftCentres i.rev : ℂ) ∧
      (leftCentres i : ℂ) = -(rightCentres i.rev : ℂ) := by
  fin_cases i <;> simp [leftCentres, rightCentres] <;> norm_num

variable {m : (CobBicat.of circle).sum (CobBicat.of circle) ⟶ CobBicat.of circle}
  {ι : BordismB.carrier m → ℂ} {ιC : BordismB.carrier (𝟙 (CobBicat.of circle)) → ℂ}
  {ιL : BordismB.carrier (leftTree m) → ℂ} {ιR : BordismB.carrier (rightTree m) → ℂ}
  {T : CollarDiffeo m (BordismB.readIn m
    (Tight.sumComm (CobBicat.of circle) (CobBicat.of circle)))} {h : ℂ → ℂ}

/-- In the models the outer braiding, moved through the inner pair of pants on its left, is the
half twist. -/
theorem secondMiddleDiffeo_apply (hs : IsStandardPants m ι) (hM : IsTreeModels m ι ιC ιL ιR)
    (hh : IsPlanarHalfTwist (-1) h) (hT : ∀ x, ι (T x) = h (ι x))
    (y : BordismB.carrier (leftTree m)) :
    ιR (secondMiddleDiffeo T y) = h (ιL y) := by
  have e : ∀ w : BordismB.carrier (BordismB.readOut (homSum m (𝟙 (CobBicat.of circle)))
      (Tight.sumComm (CobBicat.of circle) (CobBicat.of circle))),
      (slideDiffeo (Tight.sumComm _ _) (homSum m (𝟙 (CobBicat.of circle))) m).symm
      (glueL (homSum m (𝟙 (CobBicat.of circle))) (BordismB.readIn m (Tight.sumComm _ _)) w) =
      glueL (BordismB.readOut (homSum m (𝟙 (CobBicat.of circle))) (Tight.sumComm _ _)) m w :=
    fun w => (CollarDiffeo.toDiffeomorph _).symm_apply_eq.2
      (slideDiffeo_glueL (Tight.sumComm _ _) (homSum m (𝟙 (CobBicat.of circle))) m w).symm
  have e' : ∀ w : BordismB.carrier m,
      (slideDiffeo (Tight.sumComm _ _) (homSum m (𝟙 (CobBicat.of circle))) m).symm
      (glueR (homSum m (𝟙 (CobBicat.of circle))) (BordismB.readIn m (Tight.sumComm _ _)) w) =
      glueR (BordismB.readOut (homSum m (𝟙 (CobBicat.of circle))) (Tight.sumComm _ _)) m w :=
    fun w => (CollarDiffeo.toDiffeomorph _).symm_apply_eq.2
      (slideDiffeo_glueR (Tight.sumComm _ _) (homSum m (𝟙 (CobBicat.of circle))) m w).symm
  rcases glue_cases (homSum m (𝟙 (CobBicat.of circle))) m y with ⟨w, rfl⟩ | ⟨v, rfl⟩
  · have hy : secondMiddleDiffeo T (glueL (homSum m (𝟙 (CobBicat.of circle))) m w) =
        glueL (homSum (𝟙 (CobBicat.of circle)) m) m
          (sumCommBordism m (𝟙 (CobBicat.of circle)) w) :=
      (congrArg _ (congrArg _ (glueDiffeo_glueL (CollarDiffeo.refl _) T w))).trans
        ((congrArg _ (e w)).trans ((glueDiffeo_glueL (secondMiddleSquare m) _ w).trans
          (congrArg _ (squareDiffeo_apply _ w))))
    rw [hy]
    have hb : ∀ z : ℂ, ‖z‖ ≤ 3 / 2 → ‖z / 12‖ ≤ 1 / 8 := fun z hz => by
      rw [norm_div, Complex.norm_ofNat]; linarith
    have hι : ∀ x, ‖ι x‖ ≤ 1 := fun x => by
      have hx := hs.isAxialModel.range_eq ▸ Set.mem_range_self (f := ι) x
      exact mem_closedBall_zero_iff.1 hx.1
    rcases w with v | c
    · refine (hM.right_pants v).trans ?_
      rw [hM.left_pants, (hh.apply_discs _ (hb _ ((hι v).trans (by norm_num)))).1]
    · refine (hM.right_cylinder c).trans ?_
      rw [hM.left_cylinder, (hh.apply_discs _ (hb _ ((hM.norm_le c).trans (by norm_num)))).2]
  · have hy : secondMiddleDiffeo T (glueR (homSum m (𝟙 (CobBicat.of circle))) m v) =
        glueR (homSum (𝟙 (CobBicat.of circle)) m) m (T v) :=
      (congrArg _ (congrArg _ (glueDiffeo_glueR (CollarDiffeo.refl _) T v))).trans
        ((congrArg _ (e' (T v))).trans (glueDiffeo_glueR (secondMiddleSquare m) _ _))
    exact (congrArg ιR hy).trans
      ((hM.right_outer (T v)).trans ((hT v).trans (congrArg h (hM.left_outer v).symm)))

variable {P : CollarDiffeo (leftTree m) (BordismB.readIn (rightTree m)
    (Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle) (CobBicat.of circle)))} {F : ℂ → ℂ}

/-- The two sides of the second hexagon of the circle have equal classes. -/
theorem ofDiffeo_secondHexagon_eq (hs : IsStandardPants m ι) (hM : IsTreeModels m ι ιC ιL ιR)
    (hF : IsMotion (1 / 96) (1 / 2) regroupPath F) (hP : ∀ x, ιR (P x) = F (ιL x))
    (hh : IsPlanarHalfTwist (-1) h) (hT : ∀ x, ι (T x) = h (ι x)) :
    Class.ofDiffeo (secondHexagonLeftDiffeo T P) =
      Class.ofDiffeo ((secondHexagonRightDiffeo T P).trans
        (readInCast (secondHexagonPerm_eq (CobBicat.of circle)).symm (leftTree m))) := by
  obtain ⟨G, hG, hGF⟩ := hF.exists_inverse
  rw [regroupPath_one_sub] at hG
  have hQ : ∀ x, ιL (regroupBackDiffeo P x) = G (ιR x) := fun x => by
    rw [regroupBackDiffeo_apply, ← hGF (ιL (P.symm x)), ← hP]
    exact congrArg (fun y => G (ιR y)) (P.apply_symm_apply x)
  have h2 := isMotion_halfTwist hh
  have hmid : IsMotion (1 / 96) (1 / 2) (mirrorPath middlePath) h := by
    convert h2.refine (a' := 1 / 96) (![0, 0, 1] : Fin 3 → Fin 2) ![-(1 / 48), 1 / 48, 0]
      (fun k => by fin_cases k <;> simp <;> norm_num) using 1
    funext k s
    fin_cases k <;> simp [mirrorPath, middlePath, show (0 : Fin 3).rev = 2 from rfl,
      show (1 : Fin 3).rev = 1 from rfl, show (2 : Fin 3).rev = 0 from rfl] <;> ring
  have hleft : IsMotion (1 / 96) (1 / 2) leftLegPath (legTwist h (-1 / 4)) := by
    convert (h2.rescale (a' := 1 / 96) (R' := 1 / 2) (-1 / 4 : ℂ) (k := 1 / 12) (by norm_num)
      (fun _ : Unit => (1 / 4 : ℂ)) (by norm_num) (fun _ => by norm_num) (by norm_num)).reindex
      (![Sum.inl 0, Sum.inl 1, Sum.inr ()] : Fin 3 → Fin 2 ⊕ Unit) using 1
    · funext k
      fin_cases k <;> simp [leftLegPath, neg_div]
    · rfl
  have hright : IsMotion (1 / 96) (1 / 2) rightLegPath (legTwist h (1 / 4)) := by
    convert (h2.rescale (a' := 1 / 96) (R' := 1 / 2) (1 / 4 : ℂ) (k := 1 / 12) (by norm_num)
      (fun _ : Unit => (-(1 / 4) : ℂ)) (by norm_num) (fun _ => by norm_num) (by norm_num)).reindex
      (![Sum.inr (), Sum.inl 0, Sum.inl 1] : Fin 3 → Fin 2 ⊕ Unit) using 1
    · funext k
      fin_cases k <;> simp [rightLegPath]
    · rfl
  have hl : IsMotion (1 / 96) (1 / 2) (mirrorPath hexagonLeftPath) fun z => G (h (G z)) := by
    rw [← concat_mirror_regroup_middle]
    have h12 := hG.trans hmid fun i => congrArg Neg.neg (middlePath_zero i.rev)
    have h3 : IsMotion (1 / 96) (1 / 2)
        (fun i : Fin 3 => mirrorPath regroupPath (cycleIndex i.rev).rev) G :=
      hG.reindex fun i : Fin 3 => (cycleIndex i.rev).rev
    refine h12.trans h3 fun i => ?_
    rw [concat_mirrorPath]
    simp only [mirrorPath, Fin.rev_rev, regroupPath_cycleIndex_zero]
  have hr : IsMotion (1 / 96) (1 / 2) (mirrorPath hexagonRightPath)
      fun z => legTwist h (-1 / 4) (G (legTwist h (1 / 4) z)) := by
    rw [← concat_mirror_leg_regroup]
    have e : ∀ i : Fin 3, mirrorPath regroupPath (swapIndex i.rev).rev 0 = rightLegPath i 1 :=
        fun i => by
      simp only [mirrorPath, Fin.rev_rev, regroupPath_swapIndex_zero]
      fin_cases i <;> simp [leftLegPath, rightLegPath] <;> ring
    have h2' : IsMotion (1 / 96) (1 / 2)
        (fun i : Fin 3 => mirrorPath regroupPath (swapIndex i.rev).rev) G :=
      hG.reindex fun i : Fin 3 => (swapIndex i.rev).rev
    have h3 : IsMotion (1 / 96) (1 / 2) (fun i : Fin 3 => leftLegPath (swapIndex i.rev).rev)
        (legTwist h (-1 / 4)) := hleft.reindex fun i : Fin 3 => (swapIndex i.rev).rev
    have h12 := hright.trans h2' e
    refine h12.trans h3 fun i => ?_
    rw [concat_one e]
    fin_cases i <;>
      simp [mirrorPath, leftLegPath, swapIndex, regroupPath_one, rightCentres, halfTurn_zero] <;>
      norm_num
  have hsep : ∀ {c : Fin 3 → ℝ → ℂ}, (∀ s, IsGoodTriple fun i => c i s) →
      ∀ i j, i ≠ j → ∀ s, 2 * (1 / 64 : ℝ) ≤ ‖mirrorPath c i s - mirrorPath c j s‖ :=
    fun hc i j hij s => by
      rw [mirrorPath, mirrorPath, neg_sub_neg]
      exact ((hc s).le_norm_sub (fun e => hij (Fin.rev_injective e).symm)).trans' (by norm_num)
  have hin : ∀ {c : Fin 3 → ℝ → ℂ}, (∀ s, IsGoodTriple fun i => c i s) →
      ∀ i s, ‖mirrorPath c i s‖ + 3 * (1 / 64 : ℝ) ≤ 1 / 2 := fun hc i s => by
    rw [mirrorPath, norm_neg]
    linarith [(hc s).1 i.rev]
  refine (ofDiffeo_eq_of_upper (c := mirrorPath hexagonLeftPath)
    (c' := mirrorPath hexagonRightPath) (R := 1 / 2)
    (a := 1 / 96) (d := 1 / 64) (ι := ιR) (cen := fun y => (rightCentres (rightIndex y) : ℂ))
    rightIndex (isAxialModel_readIn hM.left (secondHexagonLeftPerm (CobBicat.of circle)))
    (by norm_num) (by norm_num) (by norm_num) (fun y => ?_) (fun y => ?_)
    (fun i => i != 2) (by norm_num) hl hr (fun i => (contDiff_hexagonPath _).1.neg)
    (fun i => (contDiff_hexagonPath _).2.neg) (hin isGoodTriple_hexagonLeftPath)
    (hin isGoodTriple_hexagonRightPath)
    (fun i => congrArg Neg.neg ((hexagonPath_zero _).2.trans (hexagonPath_zero _).1.symm))
    (fun i => congrArg Neg.neg ((hexagonPath_one _).2.trans (hexagonPath_one _).1.symm))
    (hsep isGoodTriple_hexagonLeftPath) (hsep isGoodTriple_hexagonRightPath) ?_ ?_
    (p := secondHexagonLeftDiffeo T P) (fun x => ?_) (fun x => ?_)).symm
  · rw [mirrorPath, (hexagonPath_zero _).1]
    exact (mirror_centres _).1
  · rw [mirrorPath, (hexagonPath_one _).1]
    refine Eq.trans ?_ ((mirror_centres (cycleIndex (rightIndex y).rev).rev).2.trans (by simp))
    rcases y with y | y | y <;> rfl
  · intro i j hi hj s
    simp only [bne_iff_ne, ne_eq] at hi
    simp only [bne_eq_false_iff_eq] at hj
    subst hj
    obtain ⟨-, a1, a2, -⟩ := isGoodTriple_hexagonLeftPath s
    obtain ⟨-, b1, b2, -⟩ := isGoodTriple_hexagonRightPath s
    fin_cases i <;> simp [mirrorPath] at hi ⊢
    · exact ⟨a2, b2⟩
    · exact ⟨a1, b1⟩
  · intro i j hij hup
    have a := fun s => (isGoodTriple_hexagonLeftPath s).2.2.2.1
    have b := fun s => (isGoodTriple_hexagonRightPath s).2.2.2.1
    fin_cases i <;> fin_cases j <;> simp [mirrorPath] at hij hup ⊢
    all_goals
      simp only [Complex.sub_re] at a b
      first
        | exact Or.inr fun s => ⟨by linarith [a s], by linarith [b s]⟩
        | exact Or.inl fun s => ⟨by linarith [a s], by linarith [b s]⟩
  · exact (hQ _).trans ((congrArg G (secondMiddleDiffeo_apply hs hM hh hT _)).trans
      (congrArg (fun z => G (h z)) (hQ x)))
  · refine (congrArg ιL (readInCast_apply _ _ _)).trans ?_
    exact ((legDiffeo_apply hs hM hh hT).1 _).trans (congrArg (legTwist h (-1 / 4))
      ((hQ _).trans (congrArg G ((legDiffeo_apply hs hM hh hT).2 x))))

/-- **The second hexagon law of the circle.** The associator of regrouping and the braiding of the
clockwise half twist of a standard pair of pants satisfy the law for braiding the product of two
factors past the third. -/
theorem secondHexagonLaw_circle (hs : IsStandardPants m ι) (hM : IsTreeModels m ι ιC ιL ιR)
    (hF : IsMotion (1 / 96) (1 / 2) regroupPath F) (hP : ∀ x, ιR (P x) = F (ιL x))
    (hh : IsPlanarHalfTwist (-1) h) (hT : ∀ x, ι (T x) = h (ι x))
    (α : (CobBicat.tensorAssociator 1).tensorHom m (𝟙 (CobBicat.of circle)) ≫ m ≅
      (CobBicat.tensorAssociator 1).assocApp (CobBicat.of circle) (CobBicat.of circle)
          (CobBicat.of circle) ≫
        (CobBicat.tensorAssociator 1).tensorHom (𝟙 (CobBicat.of circle)) m ≫ m)
    (β : m ≅ (CobBicat.braiding 1).bApp (CobBicat.of circle) (CobBicat.of circle) ≫ m)
    (hα : α.hom = (mapCyl (Y := CobBicat.of circle) P).hom ≫
      (inUnit (Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle) (CobBicat.of circle))
        (rightTree m)).inv)
    (hβ : β.hom = (mapCyl (Y := CobBicat.of circle) T).hom ≫
      (inUnit (Tight.sumComm (CobBicat.of circle) (CobBicat.of circle)) m).inv) :
    BalancedPseudomonoid.HexagonLaw' (CobBicat.hexagonators 1) m α β :=
  secondHexagonLaw_of_ofDiffeo_eq T P α β hα hβ (ofDiffeo_secondHexagon_eq hs hM hF hP hh hT)

end Model

end BordismPresentation

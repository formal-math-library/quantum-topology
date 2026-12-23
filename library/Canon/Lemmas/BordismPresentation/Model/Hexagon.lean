/-
The hexagon law of the circle.
-/
import Canon.Bordism.BordismBicatCells
import Canon.Lemmas.Bordism.CircleWitnesses
import Canon.Lemmas.BordismPresentation.Model.HexagonNormal
import Canon.Lemmas.BordismPresentation.Model.HexagonPaths
import Canon.Lemmas.BordismPresentation.Model.MotionClass

/-!
# The hexagon law of the circle

On a pair of pants with a standard model, the associator given by the motion which regroups the
three holes along the real axis and the braiding given by a clockwise half twist satisfy the
hexagon law: in the axial models of the two trees both sides are motions of three discs along
paths in which the same point passes above, so their classes are equal.

## Main definitions

* `BordismPresentation.Model.IsTreeModels`: axial models of the two trees of pairs of pants.

## Main results

* `BordismPresentation.Model.exists_treeModels`: the models exist.
* `BordismPresentation.Model.exists_regroupDiffeo`: the isomorphism of regrouping exists.
* `BordismPresentation.Model.hexagonLaw_circle`: the hexagon law.
-/

open CategoryTheory Bicategory
open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat
open BordismPresentation.Motion
open scoped ContDiff

noncomputable section

namespace BordismPresentation

namespace Model

/-- An axial model of a bordism is one of the bordism read through a diffeomorphism of the
incoming end. -/
theorem isAxialModel_readIn {X' X : CobBicat 1} {W : X ⟶ CobBicat.of circle}
    {ι : BordismB.carrier W → ℂ} {cen : X.as.carrier → ℂ} {dir : X.as.carrier → Circle} {r : ℝ}
    (h : IsAxialModel W ι cen dir r) (φ : Tight X' X) :
    IsAxialModel (BordismB.readIn W φ) ι (fun y => cen (φ.1 y)) (fun y => dir (φ.1 y)) r where
  isPlanarEmbedding := h.isPlanarEmbedding
  range_eq := h.range_eq.trans (congrArg _
    (φ.1.surjective.iUnion_comp fun y => Metric.ball (cen y) r).symm)
  inside _ := h.inside _
  conj_cen _ := h.conj_cen _
  inCollar_eq := let ⟨ε, hε, he⟩ := h.inCollar_eq; ⟨ε, hε, fun s y => he s (φ.1 y)⟩
  outCollar_eq := h.outCollar_eq

variable {m : (CobBicat.of circle).sum (CobBicat.of circle) ⟶ CobBicat.of circle}
  {ι : BordismB.carrier m → ℂ}

/-- The number of the circle on which a point of the end of the left tree lies. -/
def leftIndex : ((circle.sum circle).sum circle).carrier → Fin 3 :=
  Sum.elim (Sum.elim (fun _ => 0) fun _ => 1) fun _ => 2

/-- The number of the circle on which a point of the end of the right tree lies. -/
def rightIndex : (circle.sum (circle.sum circle)).carrier → Fin 3 :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) fun _ => 2)

/-- The maps `ιC`, `ιL`, `ιR` are models of the identity and of the two trees on the pair of
pants `m` with model `ι`: axial models in which each glued piece is placed by a similarity. -/
structure IsTreeModels (m : (CobBicat.of circle).sum (CobBicat.of circle) ⟶ CobBicat.of circle)
    (ι : BordismB.carrier m → ℂ) (ιC : BordismB.carrier (𝟙 (CobBicat.of circle)) → ℂ)
    (ιL : BordismB.carrier (leftTree m) → ℂ) (ιR : BordismB.carrier (rightTree m) → ℂ) :
    Prop where
  /-- The model of the left tree is axial. -/
  left : IsAxialModel (leftTree m) ιL (fun y => (leftCentres (leftIndex y) : ℂ))
    (Sum.elim (Sum.elim id id) id) (1 / 144)
  /-- The model of the right tree is axial. -/
  right : IsAxialModel (rightTree m) ιR (fun y => (rightCentres (rightIndex y) : ℂ))
    (Sum.elim id (Sum.elim id id)) (1 / 144)
  /-- The identity lies in the unit disc. -/
  norm_le : ∀ c, ‖ιC c‖ ≤ 1
  /-- The reflection of the identity preserves its product structure. -/
  exists_cylinderReflection : ∃ τ, IsFibrewise τ ∧ ∀ c, ιC (τ c) = starRingEnd ℂ (ιC c)
  /-- The inner pair of pants of the left tree. -/
  left_pants : ∀ w, ιL (glueL (homSum m (𝟙 (CobBicat.of circle))) m (Sum.inl w)) = -1 / 4 + ι w / 12
  /-- The cylinder of the left tree. -/
  left_cylinder : ∀ c,
    ιL (glueL (homSum m (𝟙 (CobBicat.of circle))) m (Sum.inr c)) = 1 / 4 + ιC c / 12
  /-- The outer pair of pants of the left tree. -/
  left_outer : ∀ v, ιL (glueR (homSum m (𝟙 (CobBicat.of circle))) m v) = ι v
  /-- The cylinder of the right tree. -/
  right_cylinder : ∀ c,
    ιR (glueL (homSum (𝟙 (CobBicat.of circle)) m) m (Sum.inl c)) = -1 / 4 + ιC c / 12
  /-- The inner pair of pants of the right tree. -/
  right_pants : ∀ w, ιR (glueL (homSum (𝟙 (CobBicat.of circle)) m) m (Sum.inr w)) = 1 / 4 + ι w / 12
  /-- The outer pair of pants of the right tree. -/
  right_outer : ∀ v, ιR (glueR (homSum (𝟙 (CobBicat.of circle)) m) m v) = ι v

/-- **Models of the two trees exist.** -/
theorem exists_treeModels (hs : IsStandardPants m ι) :
    ∃ ιC ιL ιR, IsTreeModels m ι ιC ιL ιR := by
  obtain ⟨c, hc⟩ := (BordismBicat.monoidalCells 1).hom_id (CobBicat.of circle)
  obtain ⟨ιC, g, hC, hCv, hCo⟩ :=
    hc.exists_isAxialModel isCircleSystem_id Function.surjective_id (ρ₀ := 1 / 12) (by norm_num)
      (by norm_num)
  have hVo : ∀ p : EuclideanHalfSpace 1 × Circle, Manifold.halfLineCoord p.1 ≤ 1 / 2 →
      ι (m.outCollar p) = PlanarDomain.polar 0 1 (-Manifold.halfLineCoord p.1, p.2) :=
    fun p _ => hs.outCollar_eq_polar p
  obtain ⟨ιL, hL, hL₁, hL₂, hL₃⟩ :=
    (isGluing_glueL_glueR (homSum m (𝟙 (CobBicat.of circle))) m).exists_isAxialModel_legs
      hs hs.isAxialModel hC hVo hCo
  obtain ⟨ιR, hR, hR₁, hR₂, hR₃⟩ :=
    (isGluing_glueL_glueR (homSum (𝟙 (CobBicat.of circle)) m) m).exists_isAxialModel_legs
      hs hC hs.isAxialModel hCo hVo
  refine ⟨ιC, ιL, ιR, ⟨?_, ?_, fun w => ?_, ?_, hL₁, hL₂, hL₃, hR₁, hR₂, hR₃⟩⟩
  · refine (congrArg₂ (fun c r => IsAxialModel (leftTree m) ιL c
      (Sum.elim (Sum.elim id id) id) r) ?_ ?_).mpr hL
    · funext y
      rcases y with (y | y) | y
      · change ((-13 / 48 : ℝ) : ℂ) = -1 / 4 + (-1 / 4) / 12
        norm_num
      · change ((-11 / 48 : ℝ) : ℂ) = -1 / 4 + (1 / 4) / 12
        norm_num
      · change ((1 / 4 : ℝ) : ℂ) = 1 / 4 + 0 / 12
        norm_num
    · norm_num
  · refine (congrArg₂ (fun c r => IsAxialModel (rightTree m) ιR c
      (Sum.elim id (Sum.elim id id)) r) ?_ ?_).mpr hR
    · funext y
      rcases y with y | y | y
      · change ((-1 / 4 : ℝ) : ℂ) = -1 / 4 + 0 / 12
        norm_num
      · change ((11 / 48 : ℝ) : ℂ) = 1 / 4 + (-1 / 4) / 12
        norm_num
      · change ((13 / 48 : ℝ) : ℂ) = 1 / 4 + (1 / 4) / 12
        norm_num
    · norm_num
  · have h := Set.mem_range_self (f := ιC) w
    rw [hC.range_eq] at h
    exact mem_closedBall_zero_iff.1 h.1
  · obtain ⟨τ, hτ⟩ := hC.exists_reflection
    exact ⟨τ, isFibrewise_of_model hc isCircleSystem_id hC.isPlanarEmbedding.1
      (fun u x => by rw [zero_add]; exact hCv u x) hτ, hτ⟩

variable {ιC : BordismB.carrier (𝟙 (CobBicat.of circle)) → ℂ}
  {ιL : BordismB.carrier (leftTree m) → ℂ} {ιR : BordismB.carrier (rightTree m) → ℂ}

/-- **The isomorphism of regrouping exists**, with the motion along the real axis as its map of
the plane, which commutes with complex conjugation. -/
theorem exists_regroupDiffeo (hM : IsTreeModels m ι ιC ιL ιR) :
    ∃ (P : CollarDiffeo (leftTree m) (BordismB.readIn (rightTree m)
        (Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle) (CobBicat.of circle))))
      (F : ℂ → ℂ), IsMotion (1 / 96) (1 / 2) regroupPath F ∧
        (∀ z, F (starRingEnd ℂ z) = starRingEnd ℂ (F z)) ∧ ∀ x, ιR (P x) = F (ιL x) := by
  have hg : ∀ s, IsGoodTriple fun i => (regroupLine i (Real.smoothTransition s) : ℂ) := fun s => by
    obtain ⟨hb, h10, h21⟩ :=
      regroupLine_bounds (Real.smoothTransition.nonneg s) (Real.smoothTransition.le_one s)
    exact isGoodTriple_ofReal hb h21 (le_abs.2 (Or.inr (by linarith)))
      (le_abs.2 (Or.inr (by linarith)))
  obtain ⟨F, hF, hFc⟩ := exists_isMotion_conj
    (fun i s => (regroupLine i (Real.smoothTransition s) : ℂ))
    (fun i => Complex.ofRealCLM.contDiff.comp
      (contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)))
    (a := 1 / 96) (d := 1 / 64) (R := 1 / 2) (by norm_num) (by norm_num)
    (fun i j hij s => ((hg s).le_norm_sub hij).trans' (by norm_num))
    fun i s => by linarith [(hg s).1 i]
  have h' : IsAxialModel (BordismB.readIn (rightTree m)
      (Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle) (CobBicat.of circle))) ιR
      (fun y => (rightCentres (leftIndex y) : ℂ)) (Sum.elim (Sum.elim id id) id) (1 / 144) := by
    refine (congrArg₂ (fun c d => IsAxialModel (BordismB.readIn (rightTree m)
      (Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle) (CobBicat.of circle))) ιR c d
        (1 / 144)) ?_ ?_).mpr (isAxialModel_readIn hM.right _)
    · funext y
      rcases y with (y | y) | y <;> rfl
    · funext y
      rcases y with (y | y) | y <;> rfl
  obtain ⟨P, hP⟩ := IsMotion.exists_collarDiffeo leftIndex hF hM.left h' (by norm_num) (by norm_num)
    le_rfl (fun y => (regroupPath_zero _).symm) (fun y => (regroupPath_one _).symm)
  · exact ⟨P, F, hF, fun z => hFc (fun i s => Complex.conj_ofReal _) z, hP⟩

/-- A half twist moves the two legs along the half turn. -/
theorem isMotion_halfTwist {h : ℂ → ℂ} (hh : IsPlanarHalfTwist (-1) h) :
    IsMotion (1 / 8) (1 / 2) ![fun s => -(halfTurn s / 4), fun s => halfTurn s / 4] h := by
  obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, h0, h1, hfix, hd⟩ := hh
  refine ⟨Φ, Ψ, hΦ, hΨ, hinv, h0, h1, hfix, fun i s v hv => ?_⟩
  fin_cases i
  · simpa [halfTurn, neg_div] using (hd s v hv).1
  · simpa [halfTurn] using (hd s v hv).2

variable {T : CollarDiffeo m (BordismB.readIn m
    (Tight.sumComm (CobBicat.of circle) (CobBicat.of circle)))} {h : ℂ → ℂ}

/-- In the models the outer braiding is the half twist. -/
theorem middleDiffeo_apply (hM : IsTreeModels m ι ιC ιL ιR) (hh : IsPlanarHalfTwist (-1) h)
    (hT : ∀ x, ι (T x) = h (ι x)) (y : BordismB.carrier (rightTree m)) :
    ιL (middleDiffeo T y) = h (ιR y) := by
  have e : ∀ w : BordismB.carrier (BordismB.readOut (homSum (𝟙 (CobBicat.of circle)) m)
      (Tight.sumComm (CobBicat.of circle) (CobBicat.of circle))),
      (slideDiffeo (Tight.sumComm _ _) (homSum (𝟙 (CobBicat.of circle)) m) m).symm
      (glueL (homSum (𝟙 (CobBicat.of circle)) m) (BordismB.readIn m (Tight.sumComm _ _)) w) =
      glueL (BordismB.readOut (homSum (𝟙 (CobBicat.of circle)) m) (Tight.sumComm _ _)) m w :=
    fun w => (CollarDiffeo.toDiffeomorph _).symm_apply_eq.2
      (slideDiffeo_glueL (Tight.sumComm _ _) (homSum (𝟙 (CobBicat.of circle)) m) m w).symm
  have e' : ∀ w : BordismB.carrier m,
      (slideDiffeo (Tight.sumComm _ _) (homSum (𝟙 (CobBicat.of circle)) m) m).symm
      (glueR (homSum (𝟙 (CobBicat.of circle)) m) (BordismB.readIn m (Tight.sumComm _ _)) w) =
      glueR (BordismB.readOut (homSum (𝟙 (CobBicat.of circle)) m) (Tight.sumComm _ _)) m w :=
    fun w => (CollarDiffeo.toDiffeomorph _).symm_apply_eq.2
      (slideDiffeo_glueR (Tight.sumComm _ _) (homSum (𝟙 (CobBicat.of circle)) m) m w).symm
  rcases glue_cases (homSum (𝟙 (CobBicat.of circle)) m) m y with ⟨w, rfl⟩ | ⟨v, rfl⟩
  · have hy : middleDiffeo T (glueL (homSum (𝟙 (CobBicat.of circle)) m) m w) =
        glueL (homSum m (𝟙 (CobBicat.of circle))) m
          (sumCommBordism (𝟙 (CobBicat.of circle)) m w) :=
      (congrArg _ (congrArg _ (glueDiffeo_glueL (CollarDiffeo.refl _) T w))).trans
        ((congrArg _ (e w)).trans ((glueDiffeo_glueL (middleSquare m) _ w).trans
          (congrArg _ (squareDiffeo_apply _ w))))
    rw [hy]
    have hb : ∀ z : ℂ, ‖z‖ ≤ 3 / 2 → ‖z / 12‖ ≤ 1 / 8 := fun z hz => by
      rw [norm_div, Complex.norm_ofNat]; linarith
    have hι : ∀ x, ‖ι x‖ ≤ 1 := fun x => by
      have hx := Set.mem_range_self (f := fun v => ιR (glueR
        (homSum (𝟙 (CobBicat.of circle)) m) m v)) x
      have hx' := hM.right.range_eq ▸ Set.mem_range_self (f := ιR)
        (glueR (homSum (𝟙 (CobBicat.of circle)) m) m x)
      rw [hM.right_outer] at hx'
      exact mem_closedBall_zero_iff.1 hx'.1
    rcases w with c | v
    · refine (hM.left_cylinder c).trans ?_
      rw [hM.right_cylinder, (hh.apply_discs _ (hb _ ((hM.norm_le c).trans (by norm_num)))).1]
    · refine (hM.left_pants v).trans ?_
      rw [hM.right_pants, (hh.apply_discs _ (hb _ ((hι v).trans (by norm_num)))).2]
  · have hy : middleDiffeo T (glueR (homSum (𝟙 (CobBicat.of circle)) m) m v) =
        glueR (homSum m (𝟙 (CobBicat.of circle))) m (T v) :=
      (congrArg _ (congrArg _ (glueDiffeo_glueR (CollarDiffeo.refl _) T v))).trans
        ((congrArg _ (e' (T v))).trans (glueDiffeo_glueR (middleSquare m) _ _))
    exact (congrArg ιL hy).trans
      ((hM.left_outer (T v)).trans ((hT v).trans (congrArg h (hM.right_outer v).symm)))

/-- The half twist `h` put into the disc of radius `1 / 24` about `b`. -/
def legTwist (h : ℂ → ℂ) (b z : ℂ) : ℂ :=
  b + ((1 / 12 : ℝ) : ℂ) * h ((z - b) / ((1 / 12 : ℝ) : ℂ))

/-- A half twist put into a leg, at a point written in that leg or far from it. -/
theorem legTwist_apply (hh : IsPlanarHalfTwist (-1) h) (b : ℂ) :
    (∀ z, legTwist h b (b + z / 12) = b + h z / 12) ∧
      ∀ z, 1 / 24 ≤ ‖z - b‖ → legTwist h b z = z := by
  have hk : ((1 / 12 : ℝ) : ℂ) = 1 / 12 := by push_cast; rfl
  refine ⟨fun z => ?_, fun z hz => ?_⟩
  · rw [legTwist, hk, show (b + z / 12 - b) / (1 / 12 : ℂ) = z by ring]
    ring
  · rw [legTwist, hk, hh.apply_outside _ ?_, show b + 1 / 12 * ((z - b) / (1 / 12 : ℂ)) = z by ring]
    rw [norm_div, show ‖(1 / 12 : ℂ)‖ = 1 / 12 by norm_num]
    linarith

/-- In the models the two inner braidings are half twists put into the legs. -/
theorem legDiffeo_apply (hs : IsStandardPants m ι) (hM : IsTreeModels m ι ιC ιL ιR)
    (hh : IsPlanarHalfTwist (-1) h) (hT : ∀ x, ι (T x) = h (ι x)) :
    (∀ x, ιL (leftLegDiffeo T x) = legTwist h (-1 / 4) (ιL x)) ∧
      ∀ x, ιR (rightLegDiffeo T x) = legTwist h (1 / 4) (ιR x) := by
  have hC : ∀ c, ∀ b b' : ℂ, ‖b - b'‖ = 1 / 2 → 1 / 24 ≤ ‖b + ιC c / 12 - b'‖ := fun c b b' hb => by
    have h1 := norm_sub_norm_le (b - b') (-(ιC c / 12))
    rw [norm_neg, norm_div, Complex.norm_ofNat, hb, show b - b' - -(ιC c / 12) =
      b + ιC c / 12 - b' by ring] at h1
    linarith [hM.norm_le c]
  refine ⟨fun x => ?_, fun x => ?_⟩
  · rcases glue_cases (homSum m (𝟙 (CobBicat.of circle))) m x with ⟨w, rfl⟩ | ⟨v, rfl⟩
    · rw [show leftLegDiffeo T (glueL (homSum m (𝟙 (CobBicat.of circle))) m w) = _ from
        glueDiffeo_glueL _ _ w]
      rcases w with w | c
      · rw [hM.left_pants, (legTwist_apply hh _).1, ← hT]
        exact hM.left_pants (T w)
      · rw [hM.left_cylinder, (legTwist_apply hh _).2 _ (hC c _ _ (by norm_num))]
        exact hM.left_cylinder c
    · rw [show leftLegDiffeo T (glueR (homSum m (𝟙 (CobBicat.of circle))) m v) = _ from
        glueDiffeo_glueR _ _ v, hM.left_outer]
      have hv : 1 / 12 ≤ ‖ι v - (-1 / 4)‖ :=
        hs.isAxialModel.le_norm_sub v (Sum.inl (1 : Circle))
      exact (hM.left_outer v).trans
        ((legTwist_apply hh _).2 _ (le_trans (by norm_num) hv)).symm
  · rcases glue_cases (homSum (𝟙 (CobBicat.of circle)) m) m x with ⟨w, rfl⟩ | ⟨v, rfl⟩
    · rw [show rightLegDiffeo T (glueL (homSum (𝟙 (CobBicat.of circle)) m) m w) = _ from
        glueDiffeo_glueL _ _ w]
      rcases w with c | w
      · rw [hM.right_cylinder, (legTwist_apply hh _).2 _ (hC c _ _ (by norm_num))]
        exact hM.right_cylinder c
      · rw [hM.right_pants, (legTwist_apply hh _).1, ← hT]
        exact hM.right_pants (T w)
    · rw [show rightLegDiffeo T (glueR (homSum (𝟙 (CobBicat.of circle)) m) m v) = _ from
        glueDiffeo_glueR _ _ v, hM.right_outer]
      have hv : 1 / 12 ≤ ‖ι v - 1 / 4‖ :=
        hs.isAxialModel.le_norm_sub v (Sum.inr (1 : Circle))
      exact (hM.right_outer v).trans
        ((legTwist_apply hh _).2 _ (le_trans (by norm_num) hv)).symm

variable {P : CollarDiffeo (leftTree m) (BordismB.readIn (rightTree m)
    (Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle) (CobBicat.of circle)))} {F : ℂ → ℂ}

/-- The two sides of the hexagon of the circle have equal classes. -/
theorem ofDiffeo_hexagon_eq (hs : IsStandardPants m ι) (hM : IsTreeModels m ι ιC ιL ιR)
    (hF : IsMotion (1 / 96) (1 / 2) regroupPath F) (hP : ∀ x, ιR (P x) = F (ιL x))
    (hh : IsPlanarHalfTwist (-1) h) (hT : ∀ x, ι (T x) = h (ι x)) :
    Class.ofDiffeo (hexagonLeftDiffeo T P) = Class.ofDiffeo ((hexagonRightDiffeo T P).trans
      (readInCast (hexagonPerm_eq (CobBicat.of circle)).symm (rightTree m))) := by
  have h2 := isMotion_halfTwist hh
  have hmid : IsMotion (1 / 96) (1 / 2) middlePath h := by
    convert h2.refine (a' := 1 / 96) (![0, 1, 1] : Fin 3 → Fin 2) ![0, -(1 / 48), 1 / 48]
      (fun k => by fin_cases k <;> simp <;> norm_num) using 1
    funext k
    fin_cases k <;> simp [middlePath]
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
  have hl := (hF.trans hmid middlePath_zero).trans (hF.reindex cycleIndex)
    regroupPath_cycleIndex_zero
  have hr := (hleft.trans (hF.reindex swapIndex) regroupPath_swapIndex_zero).trans
    (hright.reindex swapIndex) rightLegPath_swapIndex_zero
  have hsep : ∀ {c : Fin 3 → ℝ → ℂ}, (∀ s, IsGoodTriple fun i => c i s) →
      ∀ i j, i ≠ j → ∀ s, 2 * (1 / 64 : ℝ) ≤ ‖c i s - c j s‖ := fun hc i j hij s =>
    ((hc s).le_norm_sub hij).trans' (by norm_num)
  have hin : ∀ {c : Fin 3 → ℝ → ℂ}, (∀ s, IsGoodTriple fun i => c i s) →
      ∀ i s, ‖c i s‖ + 3 * (1 / 64 : ℝ) ≤ 1 / 2 := fun hc i s => by linarith [(hc s).1 i]
  refine (ofDiffeo_eq_of_upper (c := hexagonLeftPath) (c' := hexagonRightPath) (R := 1 / 2)
    (a := 1 / 96) (d := 1 / 64) (ι := ιL) (cen := fun y => (leftCentres (leftIndex y) : ℂ))
    leftIndex (isAxialModel_readIn hM.right (hexagonLeftPerm (CobBicat.of circle)))
    (by norm_num) (by norm_num) (by norm_num) (fun y => (hexagonPath_zero _).1.symm) (fun y => ?_)
    (fun i => i == 0) (by norm_num) hl hr (fun i => (contDiff_hexagonPath i).1)
    (fun i => (contDiff_hexagonPath i).2) (hin isGoodTriple_hexagonLeftPath)
    (hin isGoodTriple_hexagonRightPath)
    (fun i => (hexagonPath_zero i).2.trans (hexagonPath_zero i).1.symm)
    (fun i => (hexagonPath_one i).2.trans (hexagonPath_one i).1.symm)
    (hsep isGoodTriple_hexagonLeftPath) (hsep isGoodTriple_hexagonRightPath) ?_ ?_
    (p := hexagonLeftDiffeo T P) (fun x => ?_) (fun x => ?_)).symm
  · refine Eq.trans ?_ (hexagonPath_one _).1.symm
    rcases y with (y | y) | y <;> rfl
  · intro i j hi hj s
    simp only [beq_iff_eq] at hi
    subst hi
    obtain ⟨-, a1, a2, -⟩ := isGoodTriple_hexagonLeftPath s
    obtain ⟨-, b1, b2, -⟩ := isGoodTriple_hexagonRightPath s
    fin_cases j
    · simp at hj
    · exact ⟨a1, b1⟩
    · exact ⟨a2, b2⟩
  · intro i j hij hup
    have a := fun s => (isGoodTriple_hexagonLeftPath s).2.2.2.1
    have b := fun s => (isGoodTriple_hexagonRightPath s).2.2.2.1
    fin_cases i <;> fin_cases j <;> simp at hij hup ⊢
    · exact Or.inr fun s => ⟨(a s).trans' (by norm_num), (b s).trans' (by norm_num)⟩
    · exact Or.inl fun s => ⟨(a s).trans' (by norm_num), (b s).trans' (by norm_num)⟩
  · exact (hP _).trans
      ((congrArg F (middleDiffeo_apply hM hh hT _)).trans (congrArg (fun z => F (h z)) (hP x)))
  · refine (congrArg ιR (readInCast_apply _ _ _)).trans ?_
    exact ((legDiffeo_apply hs hM hh hT).2 _).trans (congrArg (legTwist h (1 / 4))
      ((hP _).trans (congrArg F ((legDiffeo_apply hs hM hh hT).1 x))))

/-- **The hexagon law of the circle.** The associator of regrouping and the braiding of the
clockwise half twist of a standard pair of pants satisfy the hexagon law. -/
theorem hexagonLaw_circle (hs : IsStandardPants m ι) (hM : IsTreeModels m ι ιC ιL ιR)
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
    BalancedPseudomonoid.HexagonLaw (CobBicat.hexagonators 1) m α β :=
  hexagonLaw_of_ofDiffeo_eq T P α β hα hβ (ofDiffeo_hexagon_eq hs hM hF hP hh hT)

end Model

end BordismPresentation

import Canon.AlgebraicTopology.Spectrum.Diagram.AbsoluteStable.Generating.KTensor
import Canon.Lemmas.ComplementaryLemmas.WSpace.Represented

noncomputable section

namespace WSpace.KTensorSanity

open CategoryTheory PointedTop KTop KTopStar MonoidalCategory Topology OnePoint
open ComplementaryLemmas.WSpaceRepresented

attribute [local instance] KTopStar.instMonoidal

/-- The W-space `W(S¹, -)` in based k-spaces: the represented W-space, levelwise k-ified.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 1.1 (p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def circleK : KWSpace := KWSpace.ofW (representedW (sphereW 1))

/-- The interval `k(I)`, based at `0`: compact Hausdorff, its basepoint not isolated.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def intervalK : KTopStar.Obj.{0} := ofPt (kify unitInterval) (toK (0 : unitInterval))

/-- The tensor `W(S¹, -) ∧ I` (basepoint `0` of `I`) as a W-space in based k-spaces.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(printed p. 7), where the levelwise tensor of a W-space with a based space is defined.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def circleSmashInterval : KWSpace := circleK.smash intervalK

/-- The reflection `r : S¹ → S¹`, `u ↦ -u`, `∞ ↦ ∞`, a point of `W(S¹, S¹)`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(printed p. 7, pdf p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def reflect : (sphereW 1).obj ⟶ (sphereW 1).obj :=
  ⟨⟨Homeomorph.onePointCongr (Homeomorph.neg (Fin 1 → ℝ)),
    (Homeomorph.onePointCongr (Homeomorph.neg (Fin 1 → ℝ))).continuous⟩, rfl⟩

/-- At `W(S¹, -)` and `B = I` based at `0`, the evaluation
`T(S¹, S¹) × (W(S¹, S¹) ∧ I) → W(S¹, S¹) ∧ I` of the tensor is continuous on the k-product. In
`Top` (product topology, `Top` smash) the corresponding evaluation fails for this `B` in general
(`WSpace.not_continuous_smash_eval`): compactness of `I` does not help there, the k-product does.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(printed p. 7), where the tensor of a W-space with a based space is defined levelwise.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem continuous_eval_circle_interval :
    Continuous (kEval (circleK.toFunctor ⋙ tensorRight intervalK) (sphereW 1) (sphereW 1)) :=
  KWSpace.continuous_kEval_smash circleK intervalK (sphereW 1) (sphereW 1)

/-- The basepoint `0` of `I` is not isolated, and `t ↦ t` is continuous, vanishes at `0` and is
positive near it: the hypotheses on `B` of the `Top` obstruction hold for `intervalK`'s space, so
the instance above is not one where `Top` would already do.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(printed p. 7, pdf p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem interval_base_not_isolated :
    ∀ O ∈ nhds (0 : unitInterval), ∃ t ∈ O, 0 < (t : ℝ) := by
  intro O hO
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hO
  refine ⟨⟨min (ε / 2) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩, hball ?_,
    lt_min (by positivity) zero_lt_one⟩
  rw [Metric.mem_ball, Subtype.dist_eq]
  show dist (min (ε / 2) 1) 0 < ε
  rw [Real.dist_0_eq_abs, abs_of_nonneg (le_min (by positivity) zero_le_one)]
  exact (min_le_left _ _).trans_lt (half_lt_self hε)

/-- The tensor is not collapsed: at level `S¹`, the point `[id, 1]` of `W(S¹, S¹) ∧ I` is not
the basepoint. Catches a smash that collapses more than the wedge, or a tensor based at the
wrong point of `I`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(printed p. 7), where the levelwise tensor of a W-space with a based space is defined.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smash_id_one_ne_base :
    (smk (A := circleK.toFunctor.obj (sphereW 1)) (B := intervalK)
      (toK (𝟙 (sphereW 1).obj)) (toK (1 : unitInterval))) ≠
      base (circleSmashInterval.toFunctor.obj (sphereW 1)) := by
  have hid : (toK (𝟙 (sphereW 1).obj) : (circleK.toFunctor.obj (sphereW 1)).right) ≠
      base (circleK.toFunctor.obj (sphereW 1)) := fun h =>
    coe_ne_infty (0 : Fin 1 → ℝ)
      (congrArg (fun v : (circleK.toFunctor.obj (sphereW 1)).right =>
        (fromK (T := (sphereW 1).obj ⟶ (sphereW 1).obj) v).1
          ((0 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))) h)
  have h1 : (toK (1 : unitInterval) : intervalK.right) ≠ base intervalK := fun h =>
    one_ne_zero (congrArg (fun t : intervalK.right => ((fromK (T := unitInterval) t) : ℝ)) h)
  intro h
  rcases (smashMkEqIff _ _ _ _ _ _).1 h with ⟨ha, _⟩ | ⟨hw, _⟩
  · exact hid ha
  · rcases hw with hw | hw
    · exact hid hw
    · exact h1 hw

/-- The evaluation of the tensor computed at a concrete point: `kEval` of `W(S¹, -) ∧ I` at
`(r, [id, 1])` is `[r, 1]`, and `[r, 1] ≠ [id, 1]`: the W-space action reaches the `X` factor.
Catches a tensor whose maps ignore `X`'s maps (identity on levels), act on the `B` factor, or
collapse the level.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(printed p. 7), where the levelwise tensor of a W-space with a based space is defined.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem kEval_reflect_ne :
    kEval (circleK.toFunctor ⋙ tensorRight intervalK) (sphereW 1) (sphereW 1)
        (ofP (toK reflect) (smk (toK (𝟙 (sphereW 1).obj)) (toK (1 : unitInterval)))) ≠
      smk (A := circleK.toFunctor.obj (sphereW 1)) (B := intervalK)
        (toK (𝟙 (sphereW 1).obj)) (toK (1 : unitInterval)) := by
  have hid : (toK (𝟙 (sphereW 1).obj) : (circleK.toFunctor.obj (sphereW 1)).right) ≠
      base (circleK.toFunctor.obj (sphereW 1)) := fun h =>
    coe_ne_infty (0 : Fin 1 → ℝ)
      (congrArg (fun v : (circleK.toFunctor.obj (sphereW 1)).right =>
        (fromK (T := (sphereW 1).obj ⟶ (sphereW 1).obj) v).1
          ((0 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))) h)
  have h1 : (toK (1 : unitInterval) : intervalK.right) ≠ base intervalK := fun h =>
    one_ne_zero (congrArg (fun t : intervalK.right => ((fromK (T := unitInterval) t) : ℝ)) h)
  have hr : (toK (𝟙 (sphereW 1).obj ≫ reflect) : (circleK.toFunctor.obj (sphereW 1)).right) ≠
      toK (𝟙 (sphereW 1).obj) := fun h => by
    have h' := congrArg (fun v : (circleK.toFunctor.obj (sphereW 1)).right =>
      (fromK (T := (sphereW 1).obj ⟶ (sphereW 1).obj) v).1
        ((1 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))) h
    have h'' : (-(1 : Fin 1 → ℝ)) = 1 := coe_injective h'
    have h0 := congrFun h'' 0
    norm_num at h0
  intro h
  rcases (smashMkEqIff _ _ _ _ _ _).1 h with ⟨ha, _⟩ | ⟨_, hw⟩
  · exact hr ha
  · rcases hw with hw | hw
    · exact hid hw
    · exact h1 hw

/-- The halving `t ↦ t/2` of `I`, a based map `k(I) → k(I)` (`0 ↦ 0`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(printed p. 7, pdf p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def halve : intervalK ⟶ intervalK := by
  have hm : ∀ t : unitInterval, (t : ℝ) / 2 ∈ unitInterval := fun t =>
    ⟨div_nonneg t.2.1 (zero_le_two : (0 : ℝ) ≤ 2),
      (div_le_one (zero_lt_two : (0 : ℝ) < 2)).2 (t.2.2.trans (one_le_two : (1 : ℝ) ≤ 2))⟩
  have hf : Continuous fun t : unitInterval => (⟨(t : ℝ) / 2, hm t⟩ : unitInterval) :=
    (continuous_subtype_val.div_const (2 : ℝ)).subtype_mk _
  have h2 : Continuous fun x : WithGeneratedByTopology KTest.{0} unitInterval => fromK x :=
    WithGeneratedByTopology.continuous_equiv
  have h3 := hf.comp h2
  exact bmk (fun t => toK (⟨(fromK (T := unitInterval) t : ℝ) / 2, hm _⟩ : unitInterval))
    (continuous_toK_comp (A := intervalK.right) _ h3)
    (congrArg toK (Subtype.ext (zero_div (2 : ℝ))))

/-- The tensor moves with `B`: `id ∧ halve` sends `[id, 1]` to `[id, 1/2] ≠ [id, 1]` at level
`S¹`. Catches a functor in `B` that ignores `g`, or applies it to the `X` factor.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(printed p. 7), on the functoriality of the tensor in the based space.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smashHom_halve_ne :
    ap ((KWSpace.smashHom (𝟙 circleK.toFunctor) halve).app (sphereW 1)).right
        (smk (toK (𝟙 (sphereW 1).obj)) (toK (1 : unitInterval))) ≠
      smk (A := circleK.toFunctor.obj (sphereW 1)) (B := intervalK)
        (toK (𝟙 (sphereW 1).obj)) (toK (1 : unitInterval)) := by
  have hid : (toK (𝟙 (sphereW 1).obj) : (circleK.toFunctor.obj (sphereW 1)).right) ≠
      base (circleK.toFunctor.obj (sphereW 1)) := fun h =>
    coe_ne_infty (0 : Fin 1 → ℝ)
      (congrArg (fun v : (circleK.toFunctor.obj (sphereW 1)).right =>
        (fromK (T := (sphereW 1).obj ⟶ (sphereW 1).obj) v).1
          ((0 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))) h)
  intro h
  rcases (smashMkEqIff _ _ _ _ _ _).1 h with ⟨_, hb⟩ | ⟨hw, _⟩
  · have hb' : (1 : ℝ) / 2 = 1 :=
      congrArg (fun t : intervalK.right => ((fromK (T := unitInterval) t) : ℝ)) hb
    norm_num at hb'
  · rcases hw with hw | hw
    · exact hid hw
    · have hb' : (1 : ℝ) / 2 = 0 :=
        congrArg (fun t : intervalK.right => ((fromK (T := unitInterval) t) : ℝ)) hw
      norm_num at hb'

/-- The bridge at `X = W(S¹, -)`, `B = I` based at `0` (a basepoint that is not isolated) and
the reflection `r : S¹ → S¹`: the k-level `k(W(S¹, C)) ∧ k(I)` maps continuously onto the `Top`
level `W(S¹, C) ∧ I` by `[x, t] ↦ [x, t]`, commuting with the map along `r`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(printed p. 7), where the tensor of a W-space with a based space is defined levelwise.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem toSmashBased_circle_interval :
    ∃ c : ∀ C : FiniteCW.{0},
        ((KWSpace.ofW (representedW (sphereW 1))).smash
          (ofPt (kify unitInterval) (toK (0 : unitInterval)))).toFunctor.obj C |>.right →
          (smashBased (representedW (sphereW 1)) ⟨unitInterval, 0⟩).obj C,
      (∀ C, Continuous (c C)) ∧
      (∀ C (x : (representedW (sphereW 1)).obj C) (b : unitInterval),
        c C (smk (toK x) (toK b)) = SmashProduct.mk _ _ x b) ∧
      ∀ w, c (sphereW 1) (ap (((KWSpace.ofW (representedW (sphereW 1))).smash
          (ofPt (kify unitInterval) (toK (0 : unitInterval)))).toFunctor.map
            (ObjectProperty.homMk reflect)).right w) =
        ((smashBased (representedW (sphereW 1)) ⟨unitInterval, 0⟩).map
          (ObjectProperty.homMk reflect)).1 (c (sphereW 1) w) :=
  KWSpace.ofW_smash_toSmashBased (representedW (sphereW 1)) ⟨unitInterval, 0⟩
    (ObjectProperty.homMk reflect)

/-- The unit: `X ∧ S⁰ ≅ X` as functors `W → T`, for `X = W(S¹, -)` (levelwise the right unitor of
`(kTop_*, ∧, S⁰)`, natural in the level). Catches a tensor whose levels are not the smash with
`B` (for instance the product, where `X × S⁰` is two copies of `X`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(p. 7), where the tensor of a diagram space with a based space is formed levelwise by the smash
product.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smash_S0_iso : Nonempty ((circleK.smash S0).toFunctor ≅ circleK.toFunctor) :=
  ⟨Functor.isoWhiskerLeft circleK.toFunctor (rightUnitorNatIso KTopStar.Obj.{0}) ≪≫
    Functor.rightUnitor _⟩

end WSpace.KTensorSanity

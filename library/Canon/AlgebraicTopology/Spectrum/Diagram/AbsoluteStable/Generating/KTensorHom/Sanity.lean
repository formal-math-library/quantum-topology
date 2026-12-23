import Canon.AlgebraicTopology.Spectrum.Diagram.AbsoluteStable.Generating.KTensorHom
import Canon.Lemmas.ComplementaryLemmas.WSpace.Represented

noncomputable section

namespace WSpace.KTensorHomSanity

open CategoryTheory PointedTop KTop KTopStar MonoidalCategory Topology OnePoint
open ComplementaryLemmas.WSpaceRepresented WSpace.KWSpace

attribute [local instance] KTopStar.instMonoidal KTopStar.instBraided KTopStar.instSymmetric

/-- The W-space `W(S¹, -)` in based k-spaces: the represented W-space, levelwise k-ified.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 1.1 (p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def circleK : KWSpace := KWSpace.ofW (representedW (sphereW 1))

/-- The interval `k(I)`, based at `0`: compact Hausdorff, its basepoint not isolated.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def intervalK : KTopStar.Obj.{0} := ofPt (kify unitInterval) (toK (0 : unitInterval))

/-- The tensor `W(S¹, -) ∧ I` (basepoint `0` of `I`), the smash of `circleK` with `intervalK`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def circleSmashInterval : KWSpace := circleK.smash intervalK

/-- The reflection `r : S¹ → S¹`, `u ↦ -u`, `∞ ↦ ∞`, a point of `W(S¹, S¹)`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(printed p. 7, pdf p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def reflect : (sphereW 1).obj ⟶ (sphereW 1).obj :=
  ⟨⟨Homeomorph.onePointCongr (Homeomorph.neg (Fin 1 → ℝ)),
    (Homeomorph.onePointCongr (Homeomorph.neg (Fin 1 → ℝ))).continuous⟩, rfl⟩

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

/-- The levels of `W(S¹, -)` lie in `T`: each `k(W(S¹, A))` is weak Hausdorff (the
compact-open topology on maps into the Hausdorff `A` is Hausdorff, and k-ification refines it).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem levelsWH_circleK : circleK.LevelsWH := by
  have key : ∀ (T : Type) [TopologicalSpace T] [T2Space T] (t : T),
      IsWH (ofPt (kify T) (toK t)) := by
    intro T _ _ t
    refine ⟨fun K g => ?_⟩
    have hc : Continuous fun k => fromK (T := T) (g k) :=
      (WithGeneratedByTopology.continuous_equiv (X := KTest.{0}) (Y := T)).comp g.continuous
    have hr : Set.range g = fromK ⁻¹' Set.range fun k => fromK (T := T) (g k) := by
      ext x
      exact ⟨fun ⟨k, hk⟩ => ⟨k, congrArg (fromK (T := T)) hk⟩,
        fun ⟨k, hk⟩ => ⟨k, (WithGeneratedByTopology.equiv (X := KTest.{0}) (Y := T)).injective hk⟩⟩
    rw [hr]
    exact (isCompact_range hc).isClosed.preimage WithGeneratedByTopology.continuous_equiv
  intro A
  have : T2Space A.obj.carrier := A.property.1
  have : T2Space ((sphereW 1).obj ⟶ A.obj) := inferInstanceAs
    (T2Space {f : C((sphereW 1).obj, A.obj) // f (sphereW 1).obj.base = A.obj.base})
  exact key ((sphereW 1).obj ⟶ A.obj) _

/-- The tensor keeps the levels in `T` at a closed instance: `W(S¹, -) ∧ I` has weak Hausdorff
levels, by `levelsWH_smash` (`I` is Hausdorff; its basepoint is not isolated).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem levelsWH_circleSmashInterval : circleSmashInterval.LevelsWH := by
  have hI : IsWH intervalK := by
    refine ⟨fun K g => ?_⟩
    have hc : Continuous fun k => fromK (T := unitInterval) (g k) :=
      (WithGeneratedByTopology.continuous_equiv (X := KTest.{0}) (Y := unitInterval)).comp
        g.continuous
    have hr : Set.range g = fromK ⁻¹' Set.range fun k => fromK (T := unitInterval) (g k) := by
      ext x
      exact ⟨fun ⟨k, hk⟩ => ⟨k, congrArg (fromK (T := unitInterval)) hk⟩,
        fun ⟨k, hk⟩ => ⟨k, (WithGeneratedByTopology.equiv (X := KTest.{0})
          (Y := unitInterval)).injective hk⟩⟩
    rw [hr]
    exact (isCompact_range hc).isClosed.preimage WithGeneratedByTopology.continuous_equiv
  exact levelsWH_smash levelsWH_circleK hI

/-- The functor `W → T` of `W(S¹, -)` moves points: along the reflection `r : S¹ → S¹` it sends
`id ∈ W(S¹, S¹)` to `r ≠ id`. Catches a `toT` whose maps are identities or constant.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 1.1
(p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem toT_map_reflect_ne :
    ap ((circleK.toT levelsWH_circleK).map
        (ObjectProperty.homMk reflect : sphereW 1 ⟶ sphereW 1)).hom.right
        (toK (𝟙 (sphereW 1).obj)) ≠
      (toK (𝟙 (sphereW 1).obj) : (circleK.toFunctor.obj (sphereW 1)).right) := fun h => by
  have h' := congrArg (fun v : (circleK.toFunctor.obj (sphereW 1)).right =>
    (fromK (T := (sphereW 1).obj ⟶ (sphereW 1).obj) v).1
      ((1 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))) h
  have h'' : (-(1 : Fin 1 → ℝ)) = 1 := coe_injective h'
  have h0 := congrFun h'' 0
  norm_num at h0

/-- The tensor bifunctor moves with `B`, and composition in the category of `KWSpace`s is
composition of levels: `id ∧ halve` is not the identity of `W(S¹, -) ∧ I`, and its square is not
itself (`[id, 1] ↦ [id, 1/4]` against `[id, 1/2]`). Catches a bifunctor that ignores `g` and a
composition that is not levelwise.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smashBifunctor_halve :
    smashBifunctor.map ((𝟙 circleK, halve) : (circleK, intervalK) ⟶ (circleK, intervalK)) ≠
        𝟙 circleSmashInterval ∧
      smashBifunctor.map ((𝟙 circleK, halve) : (circleK, intervalK) ⟶ (circleK, intervalK)) ≫
        smashBifunctor.map ((𝟙 circleK, halve) : (circleK, intervalK) ⟶ (circleK, intervalK)) ≠
        smashBifunctor.map ((𝟙 circleK, halve) : (circleK, intervalK) ⟶ (circleK, intervalK)) := by
  have hid : (toK (𝟙 (sphereW 1).obj) : (circleK.toFunctor.obj (sphereW 1)).right) ≠
      base (circleK.toFunctor.obj (sphereW 1)) := fun h =>
    coe_ne_infty (0 : Fin 1 → ℝ)
      (congrArg (fun v : (circleK.toFunctor.obj (sphereW 1)).right =>
        (fromK (T := (sphereW 1).obj ⟶ (sphereW 1).obj) v).1
          ((0 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))) h)
  have ev : ∀ (s t : ℝ), s ≠ t → t ≠ 0 → ∀ (hs : s ∈ unitInterval) (ht : t ∈ unitInterval),
      smk (A := circleK.toFunctor.obj (sphereW 1)) (B := intervalK)
        (toK (𝟙 (sphereW 1).obj)) (toK (⟨s, hs⟩ : unitInterval)) ≠
        smk (toK (𝟙 (sphereW 1).obj)) (toK (⟨t, ht⟩ : unitInterval)) := by
    intro s t hst ht0 hs ht h
    rcases (smashMkEqIff _ _ _ _ _ _).1 h with ⟨_, hb⟩ | ⟨_, hw⟩
    · exact hst (congrArg (fun u : intervalK.right => ((fromK (T := unitInterval) u) : ℝ)) hb)
    · rcases hw with hw | hw
      · exact hid hw
      · exact ht0 (congrArg (fun u : intervalK.right => ((fromK (T := unitInterval) u) : ℝ)) hw)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := congrArg (fun f : circleSmashInterval ⟶ circleSmashInterval =>
      ap (f.hom.app (sphereW 1)).right
        (smk (toK (𝟙 (sphereW 1).obj)) (toK (1 : unitInterval)))) h
    exact ev (1 / 2) 1 (by norm_num) one_ne_zero _ _ h'
  · have h' := congrArg (fun f : circleSmashInterval ⟶ circleSmashInterval =>
      ap (f.hom.app (sphereW 1)).right
        (smk (toK (𝟙 (sphereW 1).obj)) (toK (1 : unitInterval)))) h
    exact ev (1 / 2 / 2) (1 / 2) (by norm_num) (by norm_num) _ _ h'

/-- (1.2) at a closed instance: the identity of `W(S¹, -) ∧ I`, curried by `smashHomEquiv`,
is the family `t ↦ (x ↦ [x, t])` into `F_*(W(S¹, A), W(S¹, A) ∧ I)`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, (1.2) (p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def curriedId : CurriedFamily circleK circleSmashInterval intervalK :=
  smashHomEquiv circleK circleSmashInterval intervalK (𝟙 circleSmashInterval)

/-- The curried identity is not collapsed: at level `S¹` and `t = 1` the map `x ↦ [x, 1]` is not
the constant map at the basepoint (it sends `id` to `[id, 1] ≠ ∗`). Catches a pointed
exponential law or a (1.2) that curries into constant maps, or curries in the wrong variable.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, (1.2) (p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem curriedId_one_ne_base :
    ap (curriedId.app (sphereW 1)).right (toK (1 : unitInterval)) ≠
      base (FStar (circleK.toFunctor.obj (sphereW 1))
        (circleSmashInterval.toFunctor.obj (sphereW 1))) := by
  have hid : (toK (𝟙 (sphereW 1).obj) : (circleK.toFunctor.obj (sphereW 1)).right) ≠
      base (circleK.toFunctor.obj (sphereW 1)) := fun h =>
    coe_ne_infty (0 : Fin 1 → ℝ)
      (congrArg (fun v : (circleK.toFunctor.obj (sphereW 1)).right =>
        (fromK (T := (sphereW 1).obj ⟶ (sphereW 1).obj) v).1
          ((0 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))) h)
  have h1 : (toK (1 : unitInterval) : intervalK.right) ≠ base intervalK := fun h =>
    one_ne_zero (congrArg (fun t : intervalK.right => ((fromK (T := unitInterval) t) : ℝ)) h)
  intro h
  have h' := congrArg (fun v : (FStar (circleK.toFunctor.obj (sphereW 1))
      (circleSmashInterval.toFunctor.obj (sphereW 1))).right =>
    fn (fromK v).1 (toK (𝟙 (sphereW 1).obj))) h
  change smk (A := circleK.toFunctor.obj (sphereW 1)) (B := intervalK)
      (toK (𝟙 (sphereW 1).obj)) (toK (1 : unitInterval)) =
    base (circleSmashInterval.toFunctor.obj (sphereW 1)) at h'
  rcases (smashMkEqIff _ _ _ _ _ _).1 h' with ⟨ha, _⟩ | ⟨hw, _⟩
  · exact hid ha
  · rcases hw with hw | hw
    · exact hid hw
    · exact h1 hw

/-- The pointed exponential law at a closed instance: for `φ = id` of `W(S¹, S¹) ∧ I`, the
curried map `I → F_*(W(S¹, S¹), W(S¹, S¹) ∧ I)` is continuous, and uncurrying it gives back `φ`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem pointedExpLaw_circle_interval :
    Continuous (pCurryFun (𝟙 (circleSmashInterval.toFunctor.obj (sphereW 1)))) ∧
      (pHomEquiv pointedExpLaw _ _ _).symm
          (pHomEquiv pointedExpLaw _ _ _ (𝟙 (circleSmashInterval.toFunctor.obj (sphereW 1)))) =
        𝟙 (circleSmashInterval.toFunctor.obj (sphereW 1)) :=
  ⟨pointedExpLaw.curry _, Equiv.symm_apply_apply _ _⟩

/-- A term of the standing `Tensor`: `X ∧ K₊` is levelwise the smash product itself (the
bifunctor and unit of `Models.WSpaceRepresented`; its level homeomorphisms are identities).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered
(printed p. 49).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def tensorW : Tensor where
  obj := smashBifunctor
  levelHomeo _ _ _ := Homeomorph.refl _
  levelHomeo_mapLeft := by intros; rfl
  levelHomeo_mapRight := by intros; rfl
  levelHomeo_mapW := by intros; rfl
  unit := unitIso
  levelHomeo_unit := by intros; rfl

/-- `Tensor` as the `K₊` case of the tensor in based k-spaces, at `X = W(S¹, -)`, `K = I`: the
comparison `k(W(S¹, S¹)) ∧ k(I₊) → k(W(S¹, S¹) ∧ I₊)` is continuous and keeps the two ends
`[id, 0]`, `[id, 1]` of the cylinder apart. Catches a comparison that collapses the `K` factor.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered
(printed p. 49).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smash_toTensor_circle_interval :
    ∃ c : ((KWSpace.ofW (representedW (sphereW 1))).smash
        (ofPt (kify (⟨CompHaus.of unitInterval ⊕ PUnit.{1}, Sum.inr PUnit.unit⟩ : PointedTop.{0}))
          (toK (Sum.inr PUnit.unit)))).toFunctor.obj (sphereW 1) |>.right →
        ((KWSpace.ofW ((tensorW.obj.obj (representedW (sphereW 1))).obj
          (CompHaus.of unitInterval))).toFunctor.obj (sphereW 1)).right,
      Continuous c ∧
        c (smk (toK (𝟙 (sphereW 1).obj))
          (toK (Sum.inl (0 : unitInterval) : CompHaus.of unitInterval ⊕ PUnit.{1}))) ≠
        c (smk (toK (𝟙 (sphereW 1).obj))
          (toK (Sum.inl (1 : unitInterval) : CompHaus.of unitInterval ⊕ PUnit.{1}))) := by
  obtain ⟨c, hc, hmk, -⟩ := smash_toTensor tensorW (representedW (sphereW 1))
    (CompHaus.of unitInterval) (𝟙 (sphereW 1))
  refine ⟨c (sphereW 1), hc _, fun h => ?_⟩
  have h' := ((hmk (sphereW 1) (𝟙 (sphereW 1).obj) (Sum.inl 0)).symm.trans h).trans
    (hmk (sphereW 1) (𝟙 (sphereW 1).obj) (Sum.inl 1))
  have hid : (𝟙 (sphereW 1).obj : (sphereW 1).obj ⟶ (sphereW 1).obj) ≠
      ((representedW (sphereW 1)).obj (sphereW 1)).base := fun h =>
    coe_ne_infty (0 : Fin 1 → ℝ)
      (congrArg (fun v : (sphereW 1).obj ⟶ (sphereW 1).obj =>
        v.1 ((0 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))) h)
  exact smash_mk_zero_ne_one hid (congrArg fromK h')

end WSpace.KTensorHomSanity

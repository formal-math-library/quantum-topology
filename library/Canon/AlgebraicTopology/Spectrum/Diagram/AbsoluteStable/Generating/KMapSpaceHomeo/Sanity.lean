import Canon.AlgebraicTopology.Spectrum.Diagram.AbsoluteStable.Generating.KMapSpaceHomeo
import Canon.Lemmas.ComplementaryLemmas.WSpace.Represented

noncomputable section

namespace WSpace.KMapSpaceHomeoSanity

open CategoryTheory PointedTop KTop KTopStar MonoidalCategory Topology OnePoint
open ComplementaryLemmas.WSpaceRepresented WSpace.KWSpace

/-- The interval `k(I)`, based at `0`: compact Hausdorff, its basepoint not isolated.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def ii : KTopStar.Obj.{0} := ofPt (kify unitInterval) (toK (0 : unitInterval))

/-- The point `t` of `k(I)`, the image of `t : unitInterval` under `toK`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(p. 7), in the passage that uses the unit interval `I`.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def pt (t : unitInterval) : ii.right := toK t

/-- The point `1/2` of `I`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(p. 7), in the passage that uses the unit interval `I`.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- `pt` is injective, and `pt t` is not the basepoint for `t ≠ 0`; `1/2 ≠ 0`, `1/2 ≠ 1`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(p. 7), in the passage that uses the unit interval `I`.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem pt_facts :
    Function.Injective pt ∧ (∀ t : unitInterval, t ≠ 0 → pt t ≠ base ii) ∧ half ≠ 0 ∧
      half ≠ 1 := by
  refine ⟨fun s t h => congrArg (fun s : ii.right => fromK (T := unitInterval) s) h,
    fun t ht h => ht (congrArg (fun s : ii.right => fromK (T := unitInterval) s) h),
    fun h => ?_, fun h => ?_⟩
  · have := congrArg Subtype.val h
    norm_num [half] at this
  · have := congrArg Subtype.val h
    norm_num [half] at this

/-- `[1, 1/2] ≠ [1/2, 1]` in `I ∧ I`, and `[1, 1/2] ≠ ∗`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(p. 7), in the passage that uses the smash product `I ∧ I`.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smk_one_half :
    smk (A := ii) (B := ii) (pt 1) (pt half) ≠ smk (pt half) (pt 1) ∧
      smk (A := ii) (B := ii) (pt 1) (pt half) ≠ base (smash ii ii) := by
  have h1 : pt 1 ≠ base ii := pt_facts.2.1 1 one_ne_zero
  have hh : pt half ≠ base ii := pt_facts.2.1 half pt_facts.2.2.1
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases (smashMkEqIff _ _ _ _ _ _).1 h with ⟨e, _⟩ | ⟨hw, _⟩
    · exact pt_facts.2.2.2 (pt_facts.1 e).symm
    · rcases hw with hw | hw
      · exact h1 hw
      · exact hh hw
  · rcases (smashMkEqIff _ _ _ _ _ _).1 h with ⟨e, _⟩ | ⟨hw, _⟩
    · exact h1 e
    · rcases hw with hw | hw
      · exact h1 hw
      · exact hh hw

/-- The point of `F_*(P, C)` of a based map `f : P → C`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(p. 7), in the passage that uses the based mapping space `F_*(P, C)`.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def pointOf {P C : KTopStar.Obj.{0}} (f : P ⟶ C) : FStarK P C :=
  toK ⟨toM ⟨ap f.right, f.right.hom.hom.continuous.continuousGeneratedBy⟩, ap_base f⟩

/-- The identity of `I ∧ I` as a point of `F_*(I ∧ I, I ∧ I)`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(p. 7), in the passage that uses the based mapping space `F_*(P, C)`.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def idII : FStarK (smash ii ii) (smash ii ii) := pointOf (𝟙 (smash ii ii))

/-- The enriched exponential law curries in the first variable: the image of the identity of
`I ∧ I` sends `b = 1/2` to `a ↦ [a, 1/2]`, so at `a = 1` it is `[1, 1/2]`, which is neither
`[1/2, 1]` (the swapped reading) nor the basepoint (a collapsed reading).
`expLawIso_hom_apply` applied at the closed instance.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(p. 7), in the passage on the enriched exponential law (`expLawIso`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem expLawIso_curries_first :
    fn (fromK (fn (fromK (ap (expLawIso ii ii (smash ii ii)).hom.right idII)).1 (pt half))).1
        (pt 1) = smk (pt 1) (pt half) ∧
      fn (fromK (fn (fromK (ap (expLawIso ii ii (smash ii ii)).hom.right idII)).1
        (pt half))).1 (pt 1) ≠ smk (pt half) (pt 1) ∧
      fn (fromK (fn (fromK (ap (expLawIso ii ii (smash ii ii)).hom.right idII)).1
        (pt half))).1 (pt 1) ≠ base (smash ii ii) := by
  have h := expLawIso_hom_apply (A := ii) (B := ii) (C := smash ii ii) idII (pt half) (pt 1)
  exact ⟨h, fun h' => smk_one_half.1 (h.symm.trans h'),
    fun h' => smk_one_half.2 (h.symm.trans h')⟩

/-- The inverse of the enriched exponential law uncurries: `w ↦ ([a, b] ↦ w b a)`; on the
curried identity of `I ∧ I` it gives `[1, 1/2] ↦ [1, 1/2] ≠ ∗`, and it returns the identity's
point (`fstarK_ext`). `smashUncurryK_apply` and `smashCurryK_apply` applied at the closed
instance.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(p. 7), in the passage on the enriched exponential law (`expLawIso`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem expLawIso_uncurries :
    fn (fromK (ap (expLawIso ii ii (smash ii ii)).inv.right
        (ap (expLawIso ii ii (smash ii ii)).hom.right idII))).1 (smk (pt 1) (pt half)) ≠
      base (smash ii ii) ∧
    ap (expLawIso ii ii (smash ii ii)).inv.right
        (ap (expLawIso ii ii (smash ii ii)).hom.right idII) = idII ∧
    fn (ap (smashCurryK (fstarIncl (smash ii ii) (smash ii ii))) (ofP (pt half) idII)) (pt 1) =
      fn (ap (fstarIncl (smash ii ii) (smash ii ii)) idII) (smk (pt 1) (pt half)) ∧
    fn (ap (smashUncurryK (uncurryK (fstarIncl ii (FStar ii (smash ii ii))) ≫
        fstarIncl ii (smash ii ii))
        (fun b w => (fromK (fn (fromK w).1 b)).2)
        (fun a w => congrArg (fun p : (FStar ii (smash ii ii)).right => fn (fromK p).1 a)
          (fromK w).2)) (ap (expCurry ii ii (smash ii ii)) idII)) (smk (pt 1) (pt half)) =
      smk (pt 1) (pt half) := by
  refine ⟨smk_one_half.2, fstarK_ext fun q => smash_ind (fun _ _ => rfl) q,
    smashCurryK_apply _ (ofP (pt half) idII) (pt 1),
    smashUncurryK_apply _ _ _ _ (pt 1) (pt half)⟩

/-- `continuous_smashUncurryFun` at the closed instance `A = B = I`, `C = I ∧ I`,
`T = F_*(I, F_*(I, I ∧ I))`: the function `([a, b], w) ↦ w b a` is continuous on the k-product,
and it sends `([1, 1/2], curried identity)` to `[1, 1/2] ≠ ∗`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(p. 7), on continuity of the uncurrying map out of a smash product.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem continuous_smashUncurryFun_II :
    Continuous (smashUncurryFun (A := ii) (B := ii) (C := smash ii ii)
      (uncurryK (fstarIncl ii (FStar ii (smash ii ii))) ≫ fstarIncl ii (smash ii ii))
      (fun b w => (fromK (fn (fromK w).1 b)).2)
      (fun a w => congrArg (fun p : (FStar ii (smash ii ii)).right => fn (fromK p).1 a)
        (fromK w).2)) ∧
    smashUncurryFun (A := ii) (B := ii) (C := smash ii ii)
      (uncurryK (fstarIncl ii (FStar ii (smash ii ii))) ≫ fstarIncl ii (smash ii ii))
      (fun b w => (fromK (fn (fromK w).1 b)).2)
      (fun a w => congrArg (fun p : (FStar ii (smash ii ii)).right => fn (fromK p).1 a)
        (fromK w).2)
      (ofP (smk (pt 1) (pt half)) (ap (expCurry ii ii (smash ii ii)) idII)) ≠
      base (smash ii ii) :=
  ⟨continuous_smashUncurryFun _ _ _, smk_one_half.2⟩

/-- The lift `toFStarK` of the inclusion `F_*(I, I) → Map(I, I)` is the identity on points; at the
point of the identity of `I` it keeps `1 ↦ 1 ≠ 0` (not collapsed to the basepoint).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(p. 7), on based function spaces.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem toFStarK_fstarIncl :
    ap (toFStarK (fstarIncl ii ii) fun v => (fromK v).2) (pointOf (𝟙 ii)) = pointOf (𝟙 ii) ∧
      fn (fromK (ap (toFStarK (fstarIncl ii ii) fun v => (fromK v).2) (pointOf (𝟙 ii)))).1
        (pt 1) ≠ base ii :=
  ⟨fstarK_ext fun _ => rfl, pt_facts.2.1 1 one_ne_zero⟩

/-- The W-space `W(S¹, -)` in based k-spaces: the represented W-space, levelwise k-ified.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 1.1 (p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def circleK : KWSpace := KWSpace.ofW (representedW (sphereW 1))

/-- The tensor `W(S¹, -) ∧ I` (basepoint `0` of `I`), the smash of `circleK` with `intervalK`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def circleSmashI : KWSpace := circleK.smash ii

/-- The object of the small skeleton that represents `S¹`, the image of `sphereW 1` under the
equivalence with the small model.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def circleSk : SkW := (equivSmallModel.{0} FiniteCW.{0}).functor.obj (sphereW 1)

/-- `S¹` is isomorphic in `W` to its representative `skInc circleSk`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(p. 7), where `W` is taken to be a skeletally small category of based spaces.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def circleSkIso : sphereW 1 ≅ skInc.obj circleSk :=
  (equivSmallModel.{0} FiniteCW.{0}).unitIso.app (sphereW 1)

/-- The point `j ∈ W(S¹, skInc circleSk)`, `j` the isomorphism `S¹ ≅ skInc circleSk`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(p. 7), on the represented W-space `W(S¹, -)`.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def jpt : (circleK.toFunctor.obj (skInc.obj circleSk)).right :=
  toK ((ObjectProperty.ι _).mapIso circleSkIso).hom

/-- `j` is not the basepoint (the zero map), and `[j, 1] ≠ ∗` in `W(S¹, skInc circleSk) ∧ I`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(p. 7), on the represented W-space `W(S¹, -)`.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem jpt_ne_base :
    jpt ≠ base (circleK.toFunctor.obj (skInc.obj circleSk)) ∧
      smk (A := circleK.toFunctor.obj (skInc.obj circleSk)) (B := ii) jpt (pt 1) ≠
        base (circleSmashI.toFunctor.obj (skInc.obj circleSk)) := by
  have hx : jpt ≠ base (circleK.toFunctor.obj (skInc.obj circleSk)) := fun h => by
    let j : (sphereW 1).obj ≅ (skInc.obj circleSk).obj := (ObjectProperty.ι _).mapIso circleSkIso
    have h1 := congrArg (fun v : (circleK.toFunctor.obj (skInc.obj circleSk)).right =>
      j.inv.1 ((fromK (T := (sphereW 1).obj ⟶ (skInc.obj circleSk).obj) v).1
        ((0 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ)))) h
    have h2 := congrArg (fun f : (sphereW 1).obj ⟶ (sphereW 1).obj =>
      f.1 ((0 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))) j.hom_inv_id
    exact coe_ne_infty (0 : Fin 1 → ℝ) (h2.symm.trans (h1.trans j.inv.2))
  refine ⟨hx, fun h => ?_⟩
  rcases (smashMkEqIff _ _ _ _ _ _).1 h with ⟨ha, _⟩ | ⟨hw, _⟩
  · exact hx ha
  · rcases hw with hw | hw
    · exact hx hw
    · exact pt_facts.2.1 1 one_ne_zero hw

/-- The point of the identity of `W(S¹, -) ∧ I` in `DT(W(S¹, -) ∧ I, W(S¹, -) ∧ I)`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(pp. 7–8), on the internal function objects of diagram spaces.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def idPoint : (DT (circleK.smash ii) circleSmashI).right :=
  toK (homEquivDTSet (circleK.smash ii) circleSmashI (𝟙 circleSmashI))

/-- (1.2) as a based homeomorphism, at the closed instance `X = W(S¹, -)`, `B = I`,
`Y = W(S¹, -) ∧ I`: the image of the identity sends `b = 1` to the family `x ↦ [x, 1]`, whose
coordinate at the skeleton object of `S¹` sends `j` to `[j, 1] ≠ ∗` (not collapsed, curried in
`B`); `smashDTCurry_apply` and `smashDTIso_hom_homEquivDTSet` applied.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, (1.2) (p. 7),
the adjunction between smashing with a based space `B` and the function object.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smashDTIso_circle :
    ap ((fromK (T := DTSet circleK circleSmashI) (fn (fromK
        (ap (smashDTIso circleK circleSmashI ii).hom.right idPoint)).1 (pt 1))).nat.app
          circleSk).right jpt = smk jpt (pt 1) ∧
      ap ((fromK (T := DTSet circleK circleSmashI) (fn (fromK
        (ap (smashDTIso circleK circleSmashI ii).hom.right idPoint)).1 (pt 1))).nat.app
          circleSk).right jpt ≠ base (circleSmashI.toFunctor.obj (skInc.obj circleSk)) ∧
      fn (fromK (ap (smashDTIso circleK circleSmashI ii).hom.right idPoint)).1 (pt 1) =
        ap (smashHomEquivDT circleK circleSmashI ii (𝟙 circleSmashI)).right (pt 1) := by
  have h := smashDTCurry_apply (X := circleK) (Y := circleSmashI) (B := ii) idPoint (pt 1)
    circleSk jpt
  exact ⟨h, fun h' => jpt_ne_base.2 (h.symm.trans h'),
    smashDTIso_hom_homEquivDTSet (𝟙 circleSmashI) (pt 1)⟩

/-- The inverse of (1.2) at the closed instance: it sends the curried identity back to the
identity's point, and at `[j, 1]` over the skeleton object of `S¹` it gives `[j, 1] ≠ ∗`;
`smashDTUncurry_apply` and `dtSet_ext` applied.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, (1.2) (p. 7),
the adjunction between smashing with a based space `B` and the function object.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smashDTIso_inv_circle :
    ap (smashDTIso circleK circleSmashI ii).inv.right
        (ap (smashDTIso circleK circleSmashI ii).hom.right idPoint) = idPoint ∧
      ap ((fromK (T := DTSet (circleK.smash ii) circleSmashI)
        (ap (smashDTIso circleK circleSmashI ii).inv.right
          (ap (smashDTIso circleK circleSmashI ii).hom.right idPoint))).nat.app circleSk).right
          (smk jpt (pt 1)) ≠ base (circleSmashI.toFunctor.obj (skInc.obj circleSk)) := by
  have h := smashDTUncurry_apply (X := circleK) (Y := circleSmashI) (B := ii)
    (ap (smashDTIso circleK circleSmashI ii).hom.right idPoint) circleSk jpt (pt 1)
  refine ⟨(WithGeneratedByTopology.equiv (X := KTest.{0})
    (Y := DTSet (circleK.smash ii) circleSmashI)).injective
      (dtSet_ext fun _ q => smash_ind (fun _ _ => rfl) q),
    fun h' => jpt_ne_base.2 (h.symm.trans h')⟩

/-- The point of the identity of `W(S¹, -)` in `DT(W(S¹, -), W(S¹, -))`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
pp. 7–8, pdf pp. 7–8; the passage on the internal hom of W-spaces, where the identity map gives a
point of the hom object).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def idCircle : (DT circleK circleK).right := toK (homEquivDTSet circleK circleK (𝟙 circleK))

/-- Composition of `DT` at the closed instance: `id ∘ id` is the point of `id ≫ id`
(`dtCompK_homEquivDTSet`), its coordinate at the skeleton object of `S¹` fixes `j ≠ ∗` (not the
zero map); the smash form `dtSmashComp` gives the same point at `[id, id]`, and `∗` on the wedge
(`dtCompK_base`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7; the passage on composition of the internal hom, which makes W-spaces an enriched
category).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem dtComp_circle :
    ap (dtCompK circleK circleK circleK) (ofP idCircle idCircle) =
        toK (homEquivDTSet circleK circleK (𝟙 circleK ≫ 𝟙 circleK)) ∧
      ap ((fromK (T := DTSet circleK circleK) (ap (dtCompK circleK circleK circleK)
        (ofP idCircle idCircle))).nat.app circleSk).right jpt ≠
          base (circleK.toFunctor.obj (skInc.obj circleSk)) ∧
      ap (dtSmashComp circleK circleK circleK).right (smk idCircle idCircle) =
        ap (dtCompK circleK circleK circleK) (ofP idCircle idCircle) ∧
      ap (dtSmashComp circleK circleK circleK).right (smk idCircle idCircle) ≠
        base (DT circleK circleK) ∧
      ap (dtCompK circleK circleK circleK) (ofP (base (DT circleK circleK)) idCircle) =
        base (DT circleK circleK) ∧
      ap (dtCompK circleK circleK circleK) (ofP idCircle (base (DT circleK circleK))) =
        base (DT circleK circleK) :=
  ⟨dtCompK_homEquivDTSet (𝟙 circleK) (𝟙 circleK), jpt_ne_base.1, rfl,
    fun h => jpt_ne_base.1 (congrArg (fun v : (DT circleK circleK).right =>
      ap ((fromK (T := DTSet circleK circleK) v).nat.app circleSk).right jpt) h),
    (dtCompK_base circleK circleK circleK idCircle idCircle).1,
    (dtCompK_base circleK circleK circleK idCircle idCircle).2⟩

/-- The coordinate maps of `DT` and the family lift at the closed instance: `dtCoord` reads the
coordinate of the identity at the skeleton object of `S¹` (`j ↦ j ≠ ∗`); `dtLift` of the
coordinates of `dtCompCoord` is `dtCompK`; `dtPoint` of them at `(id, id)` has the coordinate
`j ↦ j`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
pp. 7–8, pdf pp. 7–8; the passage on the internal hom of W-spaces and its levelwise coordinates).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem dtCoord_circle :
    fn (ap (dtCoord circleK circleK circleSk) idCircle) jpt = jpt ∧
      fn (ap (dtCoord circleK circleK circleSk) idCircle) jpt ≠
        base (circleK.toFunctor.obj (skInc.obj circleSk)) ∧
      fn (ap (dtCompCoord circleK circleK circleK circleSk) (ofP idCircle idCircle)) jpt = jpt ∧
      fn (ap (dtCoord circleK circleK circleSk)
        (ap (dtCompK circleK circleK circleK) (ofP idCircle idCircle))) jpt = jpt :=
  ⟨rfl, jpt_ne_base.1, rfl, rfl⟩

end WSpace.KMapSpaceHomeoSanity

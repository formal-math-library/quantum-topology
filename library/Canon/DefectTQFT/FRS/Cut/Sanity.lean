import Canon.DefectTQFT.FRS.Cut
import Canon.Lemmas.DefectTQFT.FRS.CutWitness
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutIso
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutSheet.Circle
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutSheet.Interval
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.IntervalCutIso
import Canon.Lemmas.DefectTQFT.FRS.FlatCut
import Canon.Lemmas.DefectTQFT.FRS.RoundCut
import Canon.Lemmas.DefectTQFT.FRS.StandardCuts

/-!
# Tests for cut world sheets

* Real example: the sphere with two bulk insertions at the poles, cut along the equator, is two
  spheres with two insertions each; the new field `φ` goes to the one with the old south pole.
* What fails: a mirrored collar, a collar of width `0` or `1`, a circle through an insertion, a
  constant map; a world sheet is not a cut of itself.
* Real example: the disc with two boundary insertions, cut along the horizontal diameter, is two
  such discs; what fails: the mirrored strip, exchanged end labels, an interval through an
  insertion.
* Link: on surfaces with boundary a positive frame of two vectors is a positive pair.
* Laws: a collar can be narrowed; a cut along a circle has two more bulk insertions and no new
  boundary insertion; off the annulus a cap is disjoint from the rest.
* Laws: a cut exists exactly along collars, for every sheet and any fields; two cuts along a
  circle, or along an interval, are isomorphic world sheets by a map that respects the pieces.
-/

noncomputable section

universe w v u

namespace DefectTQFT.FRS.CutTest

open CategoryTheory MonoidalCategory MonObj RibbonGraphB Set DefectTQFT.RoundSheets
open DefectTQFT.RoundSphere
open scoped Manifold ContDiff Topology

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A]

/-- For two vectors on a surface with boundary a positive frame is a positive pair. -/
theorem isPositiveFrame_pair_iff {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] [IsManifold (𝓡∂ 2) ∞ X]
    (o : Manifold.Orientation (𝓡∂ 2) X) (x : X) (u v : TangentSpace (𝓡∂ 2) x) :
    IsPositiveFrame o x ![u, v] ↔ IsPositivePair o x u v :=
  ⟨fun ⟨_, b, hb, ho⟩ => ⟨b, hb, ho⟩, fun ⟨b, hb, ho⟩ => ⟨finrank_euclideanSpace_fin, b, hb, ho⟩⟩

/-- Two coverings by pieces that identify the same points have bases in bijection over the
pieces. -/
theorem existsUnique_bijective_of_cover {P S T : Type*} (q : P → S) (q' : P → T)
    (hq : Function.Surjective q) (hq' : Function.Surjective q')
    (h : ∀ a b, q a = q b ↔ q' a = q' b) :
    ∃! g : S → T, Function.Bijective g ∧ ∀ a, g (q a) = q' a := by
  have hg : ∀ a, q' (Function.surjInv hq (q a)) = q' a := fun a =>
    (h _ _).1 (Function.surjInv_eq hq (q a))
  refine ⟨fun y => q' (Function.surjInv hq y), ⟨⟨fun y y' e => ?_, fun t => ?_⟩, hg⟩,
    fun g hg' => funext fun y => ?_⟩
  · obtain ⟨a, rfl⟩ := hq y
    obtain ⟨b, rfl⟩ := hq y'
    exact (h a b).2 ((hg a).symm.trans (e.trans (hg b)))
  · obtain ⟨a, rfl⟩ := hq' t
    exact ⟨q a, hg a⟩
  · obtain ⟨a, rfl⟩ := hq y
    exact (hg'.2 a).trans (hg a).symm

section Circle

variable {l r : Bool → C} (φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A)
  (hφ : ∀ b, φ b ∈ bulkFields k A (l b) (r b))

/-- Real example: the radial projection is a collar of the equator of the two-point sphere. -/
theorem isCircleCollar_spherePair :
    IsCircleCollar (spherePair φ hφ) spaceMap (1 / 2) :=
  RoundSheets.isCircleCollar_spherePair φ hφ

variable {i j i' j' : C} (φ₁ : bulkFields k A i j) (φ₂ : bulkFields k A i' j')

/-- The cut sphere exists, with the projections as its maps and two spheres as its sheet. -/
theorem exists_circleCut_spherePair :
    ∃ (l' r' : Bool × Bool → C) (F : ∀ c, (l' c ⊗ A) ⊗ r' c ⟶ A)
      (hF : ∀ c, F c ∈ bulkFields k A (l' c) (r' c))
      (Y : CircleCut (spherePair φ hφ) spaceMap (1 / 2) i j i' j' φ₁ φ₂),
      Y.sheet = spherePairs F hF ∧ HEq Y.rest restMap ∧ HEq Y.cap capMap :=
  ⟨_, _, _, _, roundCut φ hφ φ₁ φ₂, rfl, HEq.rfl, HEq.rfl⟩

/-- A value: the new north pole, with `φ₁`, lies on the sphere of the old south pole, the new
south pole on that of the old north pole. -/
theorem roundCut_values :
    let Y := roundCut φ hφ φ₁ φ₂
    Y.sheet.bulkPt (Y.bulkEquiv (Sum.inr true)) =
      (Sum.inl (toSheet (polePt true)) : Sheet ⊕ Sheet) ∧
      Y.sheet.bulkPt (Y.bulkEquiv (Sum.inl false)) =
        (Sum.inl (toSheet (polePt false)) : Sheet ⊕ Sheet) ∧
      Y.sheet.bulkPt (Y.bulkEquiv (Sum.inr false)) =
        (Sum.inr (toSheet (polePt false)) : Sheet ⊕ Sheet) ∧
      Y.sheet.bulkPt (Y.bulkEquiv (Sum.inl true)) =
        (Sum.inr (toSheet (polePt true)) : Sheet ⊕ Sheet) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A value: on the cut sphere the field at the north pole of the sphere glued to the southern half
is `φ₁`, with the colours `i`, `j`, and the one at the south pole of the other sphere is `φ₂`, with
`i'`, `j'`; exchanged fields fail this. -/
theorem roundCut_fields :
    let Y := roundCut φ hφ φ₁ φ₂
    ∀ c,
      (Y.sheet.bulkPt c = (Sum.inl (toSheet (polePt true)) : Sheet ⊕ Sheet) →
        Y.sheet.bulkLeft c = i ∧ Y.sheet.bulkRight c = j ∧
          Arrow.mk (Y.sheet.bulkField c) = Arrow.mk φ₁.1) ∧
      (Y.sheet.bulkPt c = (Sum.inr (toSheet (polePt false)) : Sheet ⊕ Sheet) →
        Y.sheet.bulkLeft c = i' ∧ Y.sheet.bulkRight c = j' ∧
          Arrow.mk (Y.sheet.bulkField c) = Arrow.mk φ₂.1) := by
  intro Y c
  obtain ⟨hn, -, hs, -⟩ := roundCut_values φ hφ φ₁ φ₂
  constructor <;> intro hc
  · exact Y.sheet.bulkPt_injective (hn.trans hc.symm) ▸ Y.upper_field
  · exact Y.sheet.bulkPt_injective (hs.trans hc.symm) ▸ Y.lower_field

/-- What fails: the mirrored projection reverses orientation. -/
theorem not_isCircleCollar_mirror :
    ¬ IsCircleCollar (spherePair φ hφ) (fun p => spaceMap (p.1, -p.2.1, p.2.2)) (1 / 2) := by
  intro h
  let L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((-((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
  have h1 := h.positive (1, 0, 0) ⟨by simp [roundSphere], by norm_num⟩ (0, 1, 0) (0, 0, 1)
    (by simp) (by simp) (by norm_num [det3])
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) spaceMap (L (1, 0, 0)) :=
    (contMDiffAt_spaceMap (by norm_num [sqLength, L])).mdifferentiableAt (by simp)
  have hc : ∀ v, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) (spaceMap ∘ L) (1, 0, 0) v =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) spaceMap (L (1, 0, 0)) (L v) := fun v => by
    rw [mfderiv_comp_apply _ hd L.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, L.fderiv]
    rfl
  change IsPositivePair _ _ (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) (spaceMap ∘ L) (1, 0, 0) (0, 1, 0))
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) (spaceMap ∘ L) (1, 0, 0) (0, 0, 1)) at h1
  replace h1 : IsPositivePair sheetOrientation (spaceMap (L (1, 0, 0)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) spaceMap (L (1, 0, 0)) (L (0, 1, 0)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) spaceMap (L (1, 0, 0)) (L (0, 0, 1))) :=
    hc (0, 1, 0) ▸ hc (0, 0, 1) ▸ h1
  refine h1.not_swap ?_
  exact isPositivePair_spaceMap (by norm_num [sqLength, L]) (by norm_num [det3, L])

/-- What fails: a circle through an insertion. -/
theorem not_isCircleCollar_through_pole :
    ¬ IsCircleCollar (spherePair φ hφ) (fun p => spaceMap (p.2.1, p.2.2, p.1)) (1 / 2) := fun h =>
  h.bulk_notMem true ⟨(1, 0, 0), ⟨by simp [roundSphere], rfl⟩,
    (spaceMap_pole true).trans rfl⟩

/-- What fails: a map that has the derivative of the projection on the sphere, but is not twice
differentiable there. -/
theorem not_isCircleCollar_kink :
    ¬ IsCircleCollar (spherePair φ hφ) kinkMap (1 / 2) := fun h => by
  obtain ⟨O, hO, hsub, hf⟩ := h.contMDiffOn
  exact not_contMDiffAt_kinkMap (hf.contMDiffAt (hO.mem_nhds
    (hsub ⟨by simp [roundSphere], by norm_num⟩)))

end Circle

section CircleLaws

variable {X : WorldSheet k A} {f : ℝ × ℝ × ℝ → X.carrier} {ε : ℝ}

/-- What fails: widths `0` and `1`, and constant maps. -/
theorem not_isCircleCollar (f : ℝ × ℝ × ℝ → X.carrier) (x : X.carrier) (ε : ℝ) :
    ¬ IsCircleCollar X f 0 ∧ ¬ IsCircleCollar X f 1 ∧ ¬ IsCircleCollar X (fun _ => x) ε := by
  refine ⟨fun h => h.width.1.false, fun h => h.width.2.false, fun h => ?_⟩
  have hp : ∀ s : ℝ, s ^ 2 = 1 → ((s, 0, 0) : ℝ × ℝ × ℝ) ∈ equatorialAnnulus ε := fun s hs =>
    ⟨by simp [roundSphere, hs], by simpa using h.width.1⟩
  have := congrArg Prod.fst (h.injOn (hp 1 (by norm_num)) (hp (-1) (by norm_num)) rfl)
  norm_num at this

/-- A collar can be narrowed. -/
theorem isCircleCollar_mono (h : IsCircleCollar X f ε) {δ : ℝ} (h0 : 0 < δ) (hδ : δ ≤ ε) :
    IsCircleCollar X f δ := by
  have hsub : equatorialAnnulus δ ⊆ equatorialAnnulus ε := fun p hp => ⟨hp.1, hp.2.trans_le hδ⟩
  obtain ⟨O, hO, hO', hf⟩ := h.contMDiffOn
  exact ⟨⟨h0, hδ.trans_lt h.width.2⟩, ⟨O, hO, hsub.trans hO', hf⟩, h.injOn.mono hsub,
    fun p hp => h.positive p (hsub hp), (image_mono hsub).trans h.interior, h.bulk_notMem⟩

variable {i j i' j' : C} {φ₁ : bulkFields k A i j} {φ₂ : bulkFields k A i' j'}
  (Y : CircleCut X f ε i j i' j' φ₁ φ₂)

include Y in
/-- The cut has two more bulk insertions and as many boundary insertions. -/
theorem card_bulk_circleCut :
    Fintype.card Y.sheet.Bulk = Fintype.card X.Bulk + 2 ∧
      Fintype.card Y.sheet.Bdry = Fintype.card X.Bdry :=
  ⟨by rw [← Fintype.card_congr Y.bulkEquiv, Fintype.card_sum, Fintype.card_bool],
    (Fintype.card_congr Y.bdryEquiv).symm⟩

include Y in
/-- What fails: a world sheet is not a cut of itself. -/
theorem sheet_ne_self : Y.sheet ≠ X := fun h => by
  have := (card_bulk_circleCut Y).1
  rw [h] at this
  omega

include Y in
/-- Off the annulus a cap does not meet the rest, and the poles are off the annulus. -/
theorem cap_ne_rest {x : X.carrier} (hx : x ∉ f '' equator) {b : Bool} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ sphereCap ε b) (h : 0 ≤ side b * p.2.2) : Y.rest x ≠ Y.cap b p :=
  fun e => ((Y.overlap x hx b p hp).1 e).1.not_ge h

include Y in
/-- The cut is unique: two cuts with the same data are matched by one bijection over the pieces. -/
theorem circleCut_unique (Y₂ : CircleCut X f ε i j i' j' φ₁ φ₂) :
    ∃! g : Y.sheet.carrier → Y₂.sheet.carrier, Function.Bijective g ∧
      (∀ x ∉ f '' equator, g (Y.rest x) = Y₂.rest x) ∧
      ∀ b, ∀ p ∈ sphereCap ε b, g (Y.cap b p) = Y₂.cap b p := by
  let P := {x // x ∉ f '' equator} ⊕ Σ b, {p // p ∈ sphereCap ε b}
  let q : P → Y.sheet.carrier := Sum.elim (fun x => Y.rest x.1) fun z => Y.cap z.1 z.2.1
  let q' : P → Y₂.sheet.carrier := Sum.elim (fun x => Y₂.rest x.1) fun z => Y₂.cap z.1 z.2.1
  have surj : Function.Surjective q ∧ Function.Surjective q' := by
    constructor <;> intro y
    · rcases Y.cover y with ⟨x, hx, e⟩ | ⟨b, p, hp, e⟩
      exacts [⟨Sum.inl ⟨x, hx⟩, e⟩, ⟨Sum.inr ⟨b, p, hp⟩, e⟩]
    · rcases Y₂.cover y with ⟨x, hx, e⟩ | ⟨b, p, hp, e⟩
      exacts [⟨Sum.inl ⟨x, hx⟩, e⟩, ⟨Sum.inr ⟨b, p, hp⟩, e⟩]
  have hk : ∀ a b, q a = q b ↔ q' a = q' b := by
    rintro (⟨x, hx⟩ | ⟨a, p, hp⟩) (⟨x', hx'⟩ | ⟨b, p', hp'⟩)
    · exact (Y.rest_injOn.eq_iff hx hx').trans (Y₂.rest_injOn.eq_iff hx hx').symm
    · exact (Y.overlap x hx b p' hp').trans (Y₂.overlap x hx b p' hp').symm
    · exact eq_comm.trans (((Y.overlap x' hx' a p hp).trans
        (Y₂.overlap x' hx' a p hp).symm).trans eq_comm)
    · constructor <;> intro e
      · obtain ⟨rfl, rfl⟩ := Y.cap_injective a b p p' hp hp' e
        rfl
      · obtain ⟨rfl, rfl⟩ := Y₂.cap_injective a b p p' hp hp' e
        rfl
  obtain ⟨g, ⟨hb, hg⟩, hu⟩ := existsUnique_bijective_of_cover q q' surj.1 surj.2 hk
  refine ⟨g, ⟨hb, fun x hx => hg (Sum.inl ⟨x, hx⟩), fun b p hp => hg (Sum.inr ⟨b, p, hp⟩)⟩,
    fun g' hg' => hu g' ⟨hg'.1, ?_⟩⟩
  rintro (⟨x, hx⟩ | ⟨b, p, hp⟩)
  exacts [hg'.2.1 x hx, hg'.2.2 b p hp]

include Y in
/-- The map that is cut along is injective on each side of the middle, off the middle. -/
theorem circleCut_injective {p q : ℝ × ℝ × ℝ} (hp : p ∈ equatorialAnnulus ε)
    (hq : q ∈ equatorialAnnulus ε)
    (hpz : p.2.2 < 0) (hqz : q.2.2 < 0) (hpf : f p ∉ f '' equator)
    (h : f p = f q) : p = q := by
  have hmem : ∀ r : ℝ × ℝ × ℝ, r ∈ equatorialAnnulus ε → r ∈ sphereCap ε true := fun r hr =>
    ⟨hr.1, by have h2 := abs_lt.1 hr.2; simp [side]; linarith⟩
  have ep := (Y.overlap (f p) hpf true p (hmem p hp)).2 ⟨by simpa [side] using hpz, rfl⟩
  have eq' := (Y.overlap (f p) hpf true q (hmem q hq)).2 ⟨by simpa [side] using hqz, h⟩
  exact (Y.cap_injective true true p q (hmem p hp) (hmem q hq) (ep.symm.trans eq')).2

/-- A world sheet can be cut along a map exactly when it is a collar of a circle: for every
sheet, every collar and any two fields there is a cut. -/
theorem nonempty_circleCut_iff (ψ₁ : bulkFields k A i j) (ψ₂ : bulkFields k A i' j') :
    Nonempty (CircleCut X f ε i j i' j' ψ₁ ψ₂) ↔ IsCircleCollar X f ε :=
  ⟨fun ⟨Y⟩ => Y.collar, fun h => nonempty_circleCut h ψ₁ ψ₂⟩

/-- What fails: there is no cut of width `0` or `1`, nor along a constant map. -/
theorem isEmpty_circleCut (x : X.carrier) (f : ℝ × ℝ × ℝ → X.carrier) :
    IsEmpty (CircleCut X f 0 i j i' j' φ₁ φ₂) ∧ IsEmpty (CircleCut X f 1 i j i' j' φ₁ φ₂) ∧
      IsEmpty (CircleCut X (fun _ => x) ε i j i' j' φ₁ φ₂) :=
  ⟨⟨fun Y => (not_isCircleCollar f x 0).1 Y.collar⟩,
    ⟨fun Y => (not_isCircleCollar f x 0).2.1 Y.collar⟩,
    ⟨fun Y => (not_isCircleCollar f x ε).2.2 Y.collar⟩⟩

include Y in
/-- The cut is unique as a world sheet: two cuts with the same data are isomorphic by a map that
respects the pieces. -/
theorem circleCut_iso (Y₂ : CircleCut X f ε i j i' j' φ₁ φ₂) :
    ∃ g : WorldSheet.Iso Y.sheet Y₂.sheet,
      (∀ x ∉ f '' equator, g.toDiffeomorph (Y.rest x) = Y₂.rest x) ∧
        ∀ b, ∀ p ∈ sphereCap ε b, g.toDiffeomorph (Y.cap b p) = Y₂.cap b p :=
  CircleCut.exists_iso Y.collar Y Y₂

end CircleLaws

section Interval

open FlatDisc

variable {ms : Bool → Mod C A} {c : Bool → C} (ψ : ∀ b, (ms b).X ⊗ c b ⟶ (ms (!b)).X)
  (hψ : ∀ b, ψ b ∈ boundaryFields k (ms b) (ms (!b)) (c b))

theorem strip_eq (ε : ℝ) : discStrip ε = disc ∩ {p : ℝ × ℝ | |p.2| < ε} := rfl

theorem isOpen_strip (ε : ℝ) : IsOpen {p : ℝ × ℝ | |p.2| < ε} :=
  isOpen_lt continuous_snd.abs continuous_const

/-- Real example: the flat coordinates give a collar of the horizontal diameter of the disc
with two boundary insertions, from the left segment to the right. -/
theorem isIntervalCollar_discPair :
    IsIntervalCollar (discPair ms ψ hψ) flatPt (1 / 2) (ms true) (ms false) :=
  FlatDisc.isIntervalCollar_discPair ψ hψ

variable {U U' : C} (ψ₁ : boundaryFields k (ms true) (ms false) U)
  (ψ₂ : boundaryFields k (ms false) (ms true) U')

/-- The cut disc exists, with two discs as its sheet. -/
theorem exists_intervalCut_discPair :
    ∃ (c' : Bool × Bool → C) (F : ∀ q : Bool × Bool, (ms q.2).X ⊗ c' q ⟶ (ms (!q.2)).X)
      (hF : ∀ q, F q ∈ boundaryFields k (ms q.2) (ms (!q.2)) (c' q))
      (Y : IntervalCut (discPair ms ψ hψ) flatPt (1 / 2) (ms true) (ms false) U U' ψ₁ ψ₂),
      Y.sheet = discPairs ms F hF ∧ HEq Y.rest discRest ∧ HEq Y.cap discCapMap :=
  ⟨_, _, _, flatCut ψ hψ ψ₁ ψ₂, rfl, HEq.rfl, HEq.rfl⟩

/-- A value: the new upper insertion, with `ψ₁`, is on the disc of the old lower one, between a
segment labelled `ms true` and one labelled `ms false`. -/
theorem flatCut_values :
    let Y := flatCut ψ hψ ψ₁ ψ₂
    Y.sheet.bdryPt (Y.bdryEquiv (Sum.inr true)) =
        (Sum.inl (rimPath (endAngle true)) : Carrier ⊕ Carrier) ∧
      Y.sheet.bdryPt (Y.bdryEquiv (Sum.inl false)) =
        (Sum.inl (rimPath (endAngle false)) : Carrier ⊕ Carrier) ∧
      Y.sheet.bdrySource (Y.bdryEquiv (Sum.inr true)) = ms true ∧
      Y.sheet.bdrySource (Y.bdryEquiv (Sum.inr false)) = ms false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- What fails: the strip mirrored left to right. -/
theorem not_isIntervalCollar_mirror (M N : Mod C A) :
    ¬ IsIntervalCollar (discPair ms ψ hψ) (fun p => flatPt (-p.1, p.2)) (1 / 2) M N := by
  intro h
  let L : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
    (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hp : ((0, 0) : ℝ × ℝ) ∈ discStrip (1 / 2) := ⟨by simp [unitDisc], by norm_num⟩
  have h1 := h.positive (0, 0) hp (1, 0) (0, -1) (by norm_num)
  rw [strip_eq] at h1
  have hu := uniqueMDiffWithinAt_disc (p := (0, 0)) hp.1 (isOpen_strip (1 / 2)) hp.2
  have hmaps : MapsTo L (disc ∩ {p : ℝ × ℝ | |p.2| < 1 / 2})
      (disc ∩ {p : ℝ × ℝ | |p.2| < 1 / 2}) := fun q hq => by
    refine ⟨?_, by simpa [L] using hq.2⟩
    have := hq.1
    show (-q.1) ^ 2 + q.2 ^ 2 ≤ 1
    rw [neg_sq]
    exact this
  have hL0 : L (0, 0) = (0, 0) := by simp [L]
  have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) flatPt
      (disc ∩ {p : ℝ × ℝ | |p.2| < 1 / 2}) (L (0, 0)) :=
    hL0.symm ▸ ((contMDiffOn_flatPt _ hp.1).mono inter_subset_left).mdifferentiableWithinAt
      (by simp)
  have hc : ∀ v : ℝ × ℝ, mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (flatPt ∘ L)
      (disc ∩ {p : ℝ × ℝ | |p.2| < 1 / 2}) (0, 0) v =
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) flatPt (disc ∩ {p : ℝ × ℝ | |p.2| < 1 / 2})
        (L (0, 0)) (L v) := fun v => by
    rw [mfderivWithin_comp (0, 0) hd
      L.differentiableAt.differentiableWithinAt.mdifferentiableWithinAt hmaps hu,
      mfderivWithin_eq_fderivWithin,
        L.fderivWithin (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.1 hu)]
    rfl
  replace h1 : IsPositivePair BordismB.planarDisc.orientation (flatPt (L (0, 0)))
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) flatPt (disc ∩ {p : ℝ × ℝ | |p.2| < 1 / 2})
        (L (0, 0)) (L (1, 0)))
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) flatPt (disc ∩ {p : ℝ × ℝ | |p.2| < 1 / 2})
        (L (0, 0)) (L (0, -1))) :=
    hc (1, 0) ▸ hc (0, -1) ▸ h1
  refine h1.not_swap ?_
  exact isPositivePair_flatPt (hL0.symm ▸ hp.1) (isOpen_strip _) (hL0.symm ▸ hp.2)
    (by norm_num [L])

/-- What fails: exchanged end labels, if the two modules differ. -/
theorem not_isIntervalCollar_swap (hne : ms true ≠ ms false) :
    ¬ IsIntervalCollar (discPair ms ψ hψ) flatPt (1 / 2) (ms false) (ms true) := fun h => by
  have hb : flatPt (-1, 0) ∈ (𝓡∂ 2).boundary Carrier :=
    (flatPt_mem_boundary_iff (by norm_num [disc])).2 (by norm_num)
  have hr : flatPt (-1, 0) ∉ range fun b => rimPath (endAngle b) := by
    rintro ⟨b, hb⟩
    have := congrArg flatCoord hb
    rw [flatCoord_end, flatCoord_flatPt (by norm_num [disc])] at this
    simp at this
  have := h.left_label ⟨flatPt (-1, 0), hb, hr⟩ rfl
  refine hne (Eq.trans (if_pos ?_).symm this)
  rw [flatCoord_flatPt (by norm_num [disc])]
  norm_num

/-- What fails: an interval through an insertion. -/
theorem not_isIntervalCollar_through_end (M N : Mod C A) :
    ¬ IsIntervalCollar (discPair ms ψ hψ) (fun p => flatPt (p.2, p.1)) (1 / 2) M N := fun h =>
  h.bdry_notMem true ⟨(1, 0), ⟨by simp [unitDisc], rfl⟩, flatPt_pole true⟩

variable {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier} {ε : ℝ} {M N : Mod C A}

/-- What fails: widths `0` and `1`. -/
theorem not_isIntervalCollar_width (f : ℝ × ℝ → X.carrier) (M N : Mod C A) :
    ¬ IsIntervalCollar X f 0 M N ∧ ¬ IsIntervalCollar X f 1 M N :=
  ⟨fun h => h.width.1.false, fun h => h.width.2.false⟩

/-- A strip can be narrowed. -/
theorem isIntervalCollar_mono (h : IsIntervalCollar X f ε M N) {δ : ℝ} (h0 : 0 < δ) (hδ : δ ≤ ε) :
    IsIntervalCollar X f δ M N := by
  have hsub : discStrip δ ⊆ discStrip ε := fun p hp => ⟨hp.1, hp.2.trans_le hδ⟩
  refine ⟨⟨h0, hδ.trans_lt h.width.2⟩, h.contMDiffOn.mono hsub, h.injOn.mono hsub,
    fun p hp v w hvw => ?_, fun p hp => h.boundary p (hsub hp), h.bulk_notMem, h.bdry_notMem,
    h.left_label, h.right_label⟩
  have e : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f (discStrip δ) p =
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f (discStrip ε) p :=
    mfderivWithin_subset hsub (uniqueMDiffWithinAt_disc hp.1 (isOpen_strip δ) hp.2)
      ((h.contMDiffOn p (hsub hp)).mdifferentiableWithinAt (by simp))
  rw [e]
  exact h.positive p (hsub hp) v w hvw

variable {ψ₁ : boundaryFields k M N U} {ψ₂ : boundaryFields k N M U'}
  (Y : IntervalCut X f ε M N U U' ψ₁ ψ₂)

include Y in
/-- The cut has two more boundary insertions and the same bulk insertions. -/
theorem card_bdry_intervalCut :
    Fintype.card Y.sheet.Bdry = Fintype.card X.Bdry + 2 ∧
      Fintype.card Y.sheet.Bulk = Fintype.card X.Bulk :=
  ⟨by rw [← Fintype.card_congr Y.bdryEquiv, Fintype.card_sum, Fintype.card_bool],
    (Fintype.card_congr Y.bulkEquiv).symm⟩

include Y in
/-- What fails: a world sheet is not a cut of itself. -/
theorem intervalSheet_ne_self : Y.sheet ≠ X := fun h => by
  have := (card_bdry_intervalCut Y).1
  rw [h] at this
  omega

include Y in
/-- The cut is unique: two cuts with the same data are matched by one bijection over the pieces. -/
theorem intervalCut_unique (Y₂ : IntervalCut X f ε M N U U' ψ₁ ψ₂) :
    ∃! g : Y.sheet.carrier → Y₂.sheet.carrier, Function.Bijective g ∧
      (∀ x ∉ f '' chord, g (Y.rest x) = Y₂.rest x) ∧
      ∀ b, ∀ p ∈ discCap ε b, g (Y.cap b p) = Y₂.cap b p := by
  let P := {x // x ∉ f '' chord} ⊕ Σ b, {p // p ∈ discCap ε b}
  let q : P → Y.sheet.carrier := Sum.elim (fun x => Y.rest x.1) fun z => Y.cap z.1 z.2.1
  let q' : P → Y₂.sheet.carrier := Sum.elim (fun x => Y₂.rest x.1) fun z => Y₂.cap z.1 z.2.1
  have surj : Function.Surjective q ∧ Function.Surjective q' := by
    constructor <;> intro y
    · rcases Y.cover y with ⟨x, hx, e⟩ | ⟨b, p, hp, e⟩
      exacts [⟨Sum.inl ⟨x, hx⟩, e⟩, ⟨Sum.inr ⟨b, p, hp⟩, e⟩]
    · rcases Y₂.cover y with ⟨x, hx, e⟩ | ⟨b, p, hp, e⟩
      exacts [⟨Sum.inl ⟨x, hx⟩, e⟩, ⟨Sum.inr ⟨b, p, hp⟩, e⟩]
  have hk : ∀ a b, q a = q b ↔ q' a = q' b := by
    rintro (⟨x, hx⟩ | ⟨a, p, hp⟩) (⟨x', hx'⟩ | ⟨b, p', hp'⟩)
    · exact (Y.rest_injOn.eq_iff hx hx').trans (Y₂.rest_injOn.eq_iff hx hx').symm
    · exact (Y.overlap x hx b p' hp').trans (Y₂.overlap x hx b p' hp').symm
    · exact eq_comm.trans (((Y.overlap x' hx' a p hp).trans
        (Y₂.overlap x' hx' a p hp).symm).trans eq_comm)
    · constructor <;> intro e
      · obtain ⟨rfl, rfl⟩ := Y.cap_injective a b p p' hp hp' e
        rfl
      · obtain ⟨rfl, rfl⟩ := Y₂.cap_injective a b p p' hp hp' e
        rfl
  obtain ⟨g, ⟨hb, hg⟩, hu⟩ := existsUnique_bijective_of_cover q q' surj.1 surj.2 hk
  refine ⟨g, ⟨hb, fun x hx => hg (Sum.inl ⟨x, hx⟩), fun b p hp => hg (Sum.inr ⟨b, p, hp⟩)⟩,
    fun g' hg' => hu g' ⟨hg'.1, ?_⟩⟩
  rintro (⟨x, hx⟩ | ⟨b, p, hp⟩)
  exacts [hg'.2.1 x hx, hg'.2.2 b p hp]

include Y in
/-- The map that is cut along is injective on each side of the middle, off the middle. -/
theorem intervalCut_injective {p q : ℝ × ℝ} (hp : p ∈ discStrip ε) (hq : q ∈ discStrip ε)
    (hpz : p.2 < 0) (hqz : q.2 < 0) (hpf : f p ∉ f '' chord)
    (h : f p = f q) : p = q := by
  have hmem : ∀ r : ℝ × ℝ, r ∈ discStrip ε → r ∈ discCap ε true := fun r hr =>
    ⟨hr.1, by have h2 := abs_lt.1 hr.2; simp [side]; linarith⟩
  have ep := (Y.overlap (f p) hpf true p (hmem p hp)).2 ⟨by simpa [side] using hpz, rfl⟩
  have eq' := (Y.overlap (f p) hpf true q (hmem q hq)).2 ⟨by simpa [side] using hqz, h⟩
  exact (Y.cap_injective true true p q (hmem p hp) (hmem q hq) (ep.symm.trans eq')).2

/-- A world sheet can be cut along a map exactly when it is a collar of an interval from `M` to
`N`: for every sheet, every collar and any two fields there is a cut. -/
theorem nonempty_intervalCut_iff (χ : boundaryFields k M N U) (χ' : boundaryFields k N M U') :
    Nonempty (IntervalCut X f ε M N U U' χ χ') ↔ IsIntervalCollar X f ε M N :=
  ⟨fun ⟨Y⟩ => Y.collar, fun h => nonempty_intervalCut h χ χ'⟩

/-- What fails: there is no cut of width `0` or `1`. -/
theorem isEmpty_intervalCut (f : ℝ × ℝ → X.carrier) :
    IsEmpty (IntervalCut X f 0 M N U U' ψ₁ ψ₂) ∧ IsEmpty (IntervalCut X f 1 M N U U' ψ₁ ψ₂) :=
  ⟨⟨fun Y => (not_isIntervalCollar_width f M N).1 Y.collar⟩,
    ⟨fun Y => (not_isIntervalCollar_width f M N).2 Y.collar⟩⟩

include Y in
/-- The cut is unique as a world sheet: two cuts with the same data are isomorphic by a map that
respects the pieces; in particular the modules on the circles of the half-discs are determined. -/
theorem intervalCut_iso (Y₂ : IntervalCut X f ε M N U U' ψ₁ ψ₂) :
    ∃ g : WorldSheet.Iso Y.sheet Y₂.sheet,
      (∀ x ∉ f '' chord, g.toDiffeomorph (Y.rest x) = Y₂.rest x) ∧
        ∀ b, ∀ p ∈ discCap ε b, g.toDiffeomorph (Y.cap b p) = Y₂.cap b p :=
  IntervalCut.exists_iso Y.collar Y Y₂

end Interval

end DefectTQFT.FRS.CutTest

end

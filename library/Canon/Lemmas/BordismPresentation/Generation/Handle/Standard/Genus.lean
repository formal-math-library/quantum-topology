/-
The reversed counit of the pants is a slab on the cylinder with a solid cylinder.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.Standard.GenusFoot
import Canon.Lemmas.BordismPresentation.Generation.Handle.Standard.Slab
import Canon.Lemmas.BordismPresentation.Generation.Handle.Standard.Square
import Canon.Lemmas.BordismPresentation.Generation.Handle.Standard.Stadium
import Canon.Lemmas.BordismPresentation.Model.Build

/-!
# The standard handle which adds a genus

A cofold of the pants read backwards is the product of the pants with a segment, pinched over the
legs.  Cut the pants into a collar of the waist and a band between the legs: over each point of
the waist the collar gives a square, which is a slab on the cylinder, and the band gives a solid
cylinder whose two ends are discs in the top of the slab.

## Main results

* `BordismPresentation.Generation.exists_genusCell`: the slab and the cell, with the description
  of the top.
* `BordismPresentation.Generation.genusFoot_whiskered`: the feet in a whiskered cylinder.
* `BordismPresentation.Generation.hasCell_epsilonDagger`: the whiskered cell of `ε†`.
-/

open scoped Manifold ContDiff unitInterval
open Set Function Metric BordismB BordismB.TwoBordism
open Manifold (halfLineMk)

noncomputable section

namespace BordismPresentation.Generation

variable {S : BordismB (circle.sum circle) circle} {ι : S.carrier → ℂ}

/-- The incoming ends of standard pants are the two inner circles. -/
private theorem onLeg_iff_inCollar (hι : IsStandardPants S ι) (p : S.carrier) :
    OnLeg (ι p) ↔ ∃ x, p = S.inCollar (halfLineMk 0, x) := by
  obtain ⟨hemb, -, hinl, hinr, -⟩ := hι
  have h0 : (halfLineMk 0).1 0 = (0 : ℝ) := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  have hl : ∀ y : Circle, ι (S.inCollar (halfLineMk 0, Sum.inl y)) = -1 / 4 + 1 / 12 * (y : ℂ) :=
    fun y => by rw [hinl (halfLineMk 0, y), h0]; simp
  have hr : ∀ y : Circle, ι (S.inCollar (halfLineMk 0, Sum.inr y)) = 1 / 4 + 1 / 12 * (y : ℂ) :=
    fun y => by rw [hinr (halfLineMk 0, y), h0]; simp
  constructor
  · rintro (h | h)
    · refine ⟨Sum.inl ⟨12 * (ι p + 1 / 4), mem_sphere_zero_iff_norm.2 ?_⟩,
        hemb.1 (((hl _).trans ?_).symm)⟩
      · rw [norm_mul, h]; norm_num
      · simp; ring
    · refine ⟨Sum.inr ⟨12 * (ι p - 1 / 4), mem_sphere_zero_iff_norm.2 ?_⟩,
        hemb.1 (((hr _).trans ?_).symm)⟩
      · rw [norm_mul, h]; norm_num
      · simp
  · have hl' : ∀ y : Circle, ‖ι (S.inCollar (halfLineMk 0, Sum.inl y)) + 1 / 4‖ = 1 / 12 :=
      fun y => by
        rw [hl, show -1 / 4 + 1 / 12 * (y : ℂ) + 1 / 4 = 1 / 12 * (y : ℂ) by ring]
        simp
        exact Circle.norm_coe y
    have hr' : ∀ y : Circle, ‖ι (S.inCollar (halfLineMk 0, Sum.inr y)) - 1 / 4‖ = 1 / 12 :=
      fun y => by
        rw [hr, show 1 / 4 + 1 / 12 * (y : ℂ) - 1 / 4 = 1 / 12 * (y : ℂ) by ring]
        simp
        exact Circle.norm_coe y
    rintro ⟨y | y, rfl⟩
    exacts [.inl (hl' y), .inr (hr' y)]

/-- A map into the plane with values in the image of standard pants lifts to them. -/
private theorem exists_lift (hι : IsStandardPants S ι) {X : Type*} [TopologicalSpace X]
    (g : C(X, ℂ))
    (hg : ∀ x, g x ∈ {z : ℂ | ‖z‖ ≤ 1 ∧ 1 / 12 ≤ ‖z + 1 / 4‖ ∧ 1 / 12 ≤ ‖z - 1 / 4‖}) :
    ∃ g' : C(X, S.carrier), ∀ x, ι (g' x) = g x := by
  have hg' : ∀ x, ∃ p, ι p = g x := fun x => hι.2.1.ge (hg x)
  choose g' hg'' using hg'
  have hc : Topology.IsClosedEmbedding ι :=
    hι.1.2.1.continuous.isClosedEmbedding hι.1.1
  refine ⟨⟨g', hc.isEmbedding.continuous_iff.2 ?_⟩, hg''⟩
  simpa [Function.comp_def, hg''] using g.continuous

/-- The middle half of the quarters and of the middle of the segment. -/
private theorem middleHalf_eq (u : I) : middleHalf (Fold.lowArm u) = 0 ∧
    middleHalf (Fold.bottomArm u) = u ∧ middleHalf (Fold.highArm u) = 1 ∧
      middleHalf 0 = 0 ∧ middleHalf 1 = 1 := by
  obtain ⟨h0, h1⟩ := u.2
  refine ⟨max_eq_left ((min_le_right _ _).trans ?_), ?_, ?_, ?_, ?_⟩
  · show 2 * ((u : ℝ) / 4) - 1 / 2 ≤ 0; linarith
  · show max 0 (min 1 (2 * (1 / 4 + (u : ℝ) / 2) - 1 / 2)) = u
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
  · show max 0 (min 1 (2 * (1 - (u : ℝ) / 4) - 1 / 2)) = 1
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · norm_num [middleHalf]
  · norm_num [middleHalf]

variable {S' : BordismB circle (circle.sum circle)} {r : S.carrier → S'.carrier}

/-- **The slab and the cell of the reversed cofold of standard pants.**  The collar `coll` of the
waist and the band `band` cover the pants.  Off the feet the top of the slab is the target, read
through `coll` with the weight `f`; the rims of the cell are the band in the two halves of the
target. -/
theorem exists_genusCell (hι : IsStandardPants S ι)
    {W : TwoBordism (glue S' S) (BordismB.cylinder circle)}
    {q : Icc (0 : ℝ) 1 × S.carrier → W.carrier} (hq : Fold.IsCofoldMap r W q) :
    ∃ (coll : C(Circle × I, S.carrier)) (band : C(I × I, S.carrier)) (f : C(Circle, I))
      (c : (BordismB.cylinder circle).carrier × I → W.carrier)
      (b : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → W.carrier),
      IsSlab (timeReverse W) c ∧ IsCell (timeReverse W) handleEnds (footMap genusFoot) c b ∧
      range coll ∪ range band = univ ∧
      (∀ x : Circle, coll (x, 0) = S.outCollar (halfLineMk 0, x)) ∧
      (∀ l w : I, (l : ℝ) = 1 / 2 → ι (band (l, w)) = ((2 * (w : ℝ) - 1) / 6 : ℝ)) ∧
      (∀ (x : Circle) (ρ : I), W.sourceCollar (halfLineMk 0, glueL S' S (r (coll (x, ρ)))) =
          c ((cylinderDiffeomorph circle).symm
            (projIcc (0 : ℝ) 1 zero_le_one ((ρ : ℝ) / (2 + f x)), x), 1) ∧
        W.sourceCollar (halfLineMk 0, glueR S' S (coll (x, ρ))) =
          c ((cylinderDiffeomorph circle).symm
            (projIcc (0 : ℝ) 1 zero_le_one (1 - (ρ : ℝ) / (2 + f x)), x), 1)) ∧
      ∀ (l w : I) (z : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
        ((z : EuclideanSpace ℝ (Fin 2)) =
            !₂[2 * (w : ℝ) - 1, -√(1 - (2 * (w : ℝ) - 1) ^ 2)] →
          b (l, z) = W.sourceCollar (halfLineMk 0, glueL S' S (r (band (l, w))))) ∧
        ((z : EuclideanSpace ℝ (Fin 2)) =
            !₂[2 * (w : ℝ) - 1, √(1 - (2 * (w : ℝ) - 1) ^ 2)] →
          b (l, z) = W.sourceCollar (halfLineMk 0, glueR S' S (band (l, w)))) := by
  obtain ⟨collC, bandC, f₀, hci, hbi, hcov, hc0, -, -, hmeet, hendc, -, hlegc, hlegb, hrad, hend,
    hf₀, hmid⟩ := exists_band_decomposition
  obtain ⟨f, hf, hfr⟩ := exists_footWeight f₀
  obtain ⟨Φ, hΦs, hΦk, hΦ⟩ := exists_pinched_disc
  obtain ⟨Ψ, hΨs, hΨ1, hΨb, hΨk⟩ := exists_pinchedSquare f
  obtain ⟨H, hH, hHrim, hHc⟩ := exists_footReparam
  obtain ⟨coll, hcoll⟩ := exists_lift hι collC fun p => hcov ▸ .inl ⟨p, rfl⟩
  obtain ⟨band, hband⟩ := exists_lift hι bandC fun p => hcov ▸ .inr ⟨p, rfl⟩
  have hcoll0 : ∀ x : Circle, coll (x, 0) = S.outCollar (halfLineMk 0, x) := fun x => hι.1.1 <| by
    refine ((hcoll _).trans (hc0 x)).trans (Eq.symm ((hι.2.2.2.2 (halfLineMk 0, x)).trans ?_))
    rw [show (halfLineMk 0).1 0 = (0 : ℝ) from Manifold.halfLineCoord_mk_of_nonneg le_rfl]
    simp
  have hcb : range coll ∪ range band = univ := eq_univ_of_forall fun p => by
    rcases hcov.symm ▸ hι.2.1.le (mem_range_self p) with ⟨a, ha⟩ | ⟨a, ha⟩
    exacts [.inl ⟨a, hι.1.1 ((hcoll a).trans ha)⟩, .inr ⟨a, hι.1.1 ((hband a).trans ha)⟩]
  -- the slab
  let G : Circle × (I × I) → (BordismB.cylinder circle).carrier × I := fun p =>
    ((cylinderDiffeomorph circle).symm ((Ψ p).2.1, (Ψ p).1), (Ψ p).2.2)
  let g : Circle × (I × I) → W.carrier := fun p => q (p.2.2, coll (p.1, p.2.1))
  have hGk : ∀ p p', G p = G p' ↔ g p = g p' := fun p p' => by
    have h1 : G p = G p' ↔ Ψ p = Ψ p' := by
      refine ⟨fun h => ?_, fun h => by simp only [G, h]⟩
      obtain ⟨ha, hb⟩ := Prod.ext_iff.1 h
      obtain ⟨hc, hd⟩ := Prod.ext_iff.1 ((cylinderDiffeomorph circle).symm.injective ha)
      exact Prod.ext hd (Prod.ext hc hb)
    rw [h1, hΨk]
    obtain ⟨x, ρ, θ⟩ := p
    obtain ⟨x', ρ', θ'⟩ := p'
    refine Iff.trans ?_ (hq.eq_iff _ _).symm
    constructor
    · rintro (h | ⟨rfl, hw, rfl, rfl⟩)
      · rw [Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact .inl rfl
      · obtain ⟨y, hy⟩ := (onLeg_iff_inCollar hι (coll (x, 1))).1
          (hcoll (x, 1) ▸ (hlegc x 1).2 ⟨rfl, (hf x).1 hw⟩)
        exact .inr ⟨y, hy, hy⟩
    · rintro (h | ⟨y, hy, hy'⟩)
      · obtain ⟨hθ, hp⟩ := Prod.ext_iff.1 h
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1
          (hci ((hcoll _).symm.trans ((congrArg ι hp).trans (hcoll _))))
        exact .inl (Prod.ext rfl (Prod.ext rfl hθ))
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1
          (hci ((hcoll _).symm.trans ((congrArg ι (hy.trans hy'.symm)).trans (hcoll _))))
        obtain ⟨rfl, h0⟩ :=
          (hlegc x ρ).1 (hcoll (x, ρ) ▸ (onLeg_iff_inCollar hι _).2 ⟨y, hy⟩)
        exact .inr ⟨rfl, (hf x).2 h0, rfl, rfl⟩
  have hGc : Continuous G := ((cylinderDiffeomorph circle).symm.continuous.comp
    ((continuous_fst.comp (continuous_snd.comp Ψ.continuous)).prodMk
      (continuous_fst.comp Ψ.continuous))).prodMk
    (continuous_snd.comp (continuous_snd.comp Ψ.continuous))
  have hGs : Surjective G := fun ⟨a, s⟩ => by
    obtain ⟨⟨t, x⟩, rfl⟩ := (cylinderDiffeomorph circle).symm.surjective a
    obtain ⟨p, hp⟩ := hΨs (x, (t, s))
    refine ⟨p, ?_⟩
    simp only [G, hp]
    rfl
  obtain ⟨c, hcI, hcG, hcr⟩ := exists_descend hGc hGs
    (hq.continuous.comp ((continuous_snd.comp continuous_snd).prodMk
      (coll.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))))) hGk
  have hedge : ∀ (x : Circle) (ρ θ : I) (t : I) (s : I), (ρ = 0 ∨ θ = 0 ∨ ρ = 1 ∨ θ = 1) →
      squareR (f x) ρ θ = t → squareS ρ θ = s →
      c ((cylinderDiffeomorph circle).symm (t, x), s) = q (θ, coll (x, ρ)) := by
    intro x ρ θ t s he hr hs
    obtain ⟨h1, h2⟩ := hΨb x ρ θ he
    have e : G (x, (ρ, θ)) = ((cylinderDiffeomorph circle).symm (t, x), s) := by
      have e1 : (Ψ (x, (ρ, θ))).2.1 = t := Subtype.ext (h1.trans hr)
      have e2 : (Ψ (x, (ρ, θ))).2.2 = s := Subtype.ext (h2.trans hs)
      simp only [G, e1, e2, hΨ1]
    exact (congrArg c e).symm.trans (hcG _)
  have hbot : ∀ (x : Circle) (θ : I), squareR (f x) 0 θ = middleHalf θ := fun x θ => by
    have : (2 : ℝ) + f x ≠ 0 := by linarith [(f x).2.1]
    rw [squareR]; field_simp; ring
  have hside : ∀ (x : Circle) (θ t s : I), middleHalf θ = t → squareS 0 θ = s →
      c ((cylinderDiffeomorph circle).symm (t, x), s) = q (θ, S.outCollar (halfLineMk 0, x)) :=
    fun x θ t s ht hs => (hedge x 0 θ t s (.inl rfl) ((hbot x θ).trans ht) hs).trans
      (congrArg (fun p => q (θ, p)) (hcoll0 x))
  have hflip : ∀ (u : I) (x : Circle), cylinderFlip circle
      ((cylinderDiffeomorph circle).symm (u, x)) =
        (cylinderDiffeomorph circle).symm (segmentFlip u, x) := fun _ _ => rfl
  have hin0 : ∀ x : Circle, (BordismB.cylinder circle).inCollar (halfLineMk 0, x) =
      (cylinderDiffeomorph circle).symm ((0 : I), x) := fun x => Prod.ext (Subtype.ext (by
    show ((cylinderInCollar circle.carrier (halfLineMk 0, x)).1 : ℝ) = 0
    rw [cylinderInCollar_fst, Manifold.halfLineCoord_mk_of_nonneg le_rfl]
    simp [collarProfile])) rfl
  have hout0 : ∀ x : Circle, (BordismB.cylinder circle).outCollar (halfLineMk 0, x) =
      (cylinderDiffeomorph circle).symm ((1 : I), x) := fun x => Prod.ext (Subtype.ext (by
    show ((cylinderOutCollar circle.carrier (halfLineMk 0, x)).1 : ℝ) = 1
    rw [cylinderOutCollar_fst, Manifold.halfLineCoord_mk_of_nonneg le_rfl]
    simp [collarProfile])) rfl
  have hslab : IsSlab (timeReverse W) c := by
    refine ⟨c.continuous, hcI, fun p => ?_, fun u x => ?_, fun u x => ?_⟩
    · obtain ⟨⟨u, x⟩, rfl⟩ := (cylinderDiffeomorph circle).symm.surjective p
      refine (hside x (Fold.bottomArm u) u 0 (middleHalf_eq u).2.1 ?_).trans (hq.target u x)
      show max 0 (max (max (1 - 4 * (1 / 4 + (u : ℝ) / 2)) (4 * (1 / 4 + (u : ℝ) / 2) - 3)) 0) = 0
      exact max_eq_left (max_le (max_le (by linarith [u.2.1]) (by linarith [u.2.2])) le_rfl)
    · show c ((BordismB.cylinder circle).inCollar (halfLineMk 0, x), u) =
        W.inCollar (halfLineMk 0, cylinderFlip circle ((cylinderDiffeomorph circle).symm (u, x)))
      refine (congrArg (fun p => c (p, u)) (hin0 x)).trans (Eq.trans ?_
        (congrArg (fun p => W.inCollar (halfLineMk 0, p)) (hflip u x)).symm)
      refine (hside x (Fold.lowArm (segmentFlip u)) 0 u (middleHalf_eq _).1 ?_).trans
        (hq.inSide (segmentFlip u) x)
      show max 0 (max (max (1 - 4 * (((segmentFlip u : I) : ℝ) / 4))
        (4 * (((segmentFlip u : I) : ℝ) / 4) - 3)) 0) = u
      rw [coe_segmentFlip, show 1 - 4 * ((1 - (u : ℝ)) / 4) = u by ring,
        show 4 * ((1 - (u : ℝ)) / 4) - 3 = -(u : ℝ) - 2 by ring,
        max_eq_left (by linarith [u.2.1] : -(u : ℝ) - 2 ≤ u), max_eq_left u.2.1,
        max_eq_right u.2.1]
    · show c ((BordismB.cylinder circle).outCollar (halfLineMk 0, x), u) =
        W.outCollar (halfLineMk 0, cylinderFlip circle ((cylinderDiffeomorph circle).symm (u, x)))
      refine (congrArg (fun p => c (p, u)) (hout0 x)).trans (Eq.trans ?_
        (congrArg (fun p => W.outCollar (halfLineMk 0, p)) (hflip u x)).symm)
      refine (hside x (Fold.highArm (segmentFlip u)) 1 u (middleHalf_eq _).2.2.1 ?_).trans
        (hq.outSide (segmentFlip u) x)
      show max 0 (max (max (1 - 4 * (1 - ((segmentFlip u : I) : ℝ) / 4))
        (4 * (1 - ((segmentFlip u : I) : ℝ) / 4) - 3)) 0) = u
      rw [coe_segmentFlip, show 1 - 4 * (1 - (1 - (u : ℝ)) / 4) = -(u : ℝ) - 2 by ring,
        show 4 * (1 - (1 - (u : ℝ)) / 4) - 3 = (u : ℝ) by ring,
        max_eq_right (by linarith [u.2.1] : -(u : ℝ) - 2 ≤ u), max_eq_left u.2.1,
        max_eq_right u.2.1]
  -- the cell
  let F : I × (I × I) → I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := Prod.map id Φ
  let gb : I × (I × I) → W.carrier := fun p => q (p.2.1, band (p.1, p.2.2))
  have hFk : ∀ p p', F p = F p' ↔ gb p = gb p' := by
    rintro ⟨l, θ, w⟩ ⟨l', θ', w'⟩
    show (l, Φ (θ, w)) = (l', Φ (θ', w')) ↔ q (θ, band (l, w)) = q (θ', band (l', w'))
    rw [Prod.mk.injEq, hΦk, hq.eq_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, h | ⟨h, h01⟩⟩
      · obtain ⟨rfl, rfl⟩ := h
        exact .inl rfl
      · obtain rfl : w = w' := h
        obtain ⟨y, hy⟩ := (onLeg_iff_inCollar hι _).1 (hband (l, w) ▸ (hlegb l w).2 h01)
        exact .inr ⟨y, hy, hy⟩
    · rintro (h | ⟨y, hy, hy'⟩)
      · obtain ⟨rfl, hp⟩ := Prod.mk.inj h
        obtain ⟨rfl, rfl⟩ :=
          Prod.ext_iff.1 (hbi ((hband _).symm.trans ((congrArg ι hp).trans (hband _))))
        exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1
          (hbi ((hband _).symm.trans ((congrArg ι (hy.trans hy'.symm)).trans (hband _))))
        exact ⟨rfl, .inr ⟨rfl,
          (hlegb l w).1 (hband (l, w) ▸ (onLeg_iff_inCollar hι _).2 ⟨y, hy⟩)⟩⟩
  obtain ⟨b₀, hb₀i, hb₀, hb₀r⟩ := exists_descend (f := F) (g := gb)
    (continuous_id.prodMap Φ.continuous) (surjective_id.prodMap hΦs)
    (hq.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
      (band.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))) hFk
  let b : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → W.carrier := b₀ ∘ Prod.map id H
  have hb : ∀ l z θ w, H z = Φ (θ, w) → b (l, z) = q (θ, band (l, w)) := fun l z θ w e => by
    show b₀ (l, H z) = _
    rw [e]
    exact hb₀ (l, θ, w)
  have hcell : IsCell (timeReverse W) handleEnds (footMap genusFoot) c b := by
    refine ⟨b₀.continuous.comp (continuous_id.prodMap H.continuous),
      hb₀i.comp (injective_id.prodMap hH.1), eq_univ_of_forall fun w => ?_, ?_, ?_⟩
    · obtain ⟨⟨θ, p⟩, rfl⟩ := hq.surjective w
      rcases hcb.symm ▸ mem_univ p with ⟨⟨x, ρ⟩, rfl⟩ | ⟨⟨l, v⟩, rfl⟩
      · exact .inl ⟨_, hcG (x, ρ, θ)⟩
      · obtain ⟨z, hz⟩ := hH.2 (Φ (θ, v))
        exact .inr ⟨(l, z), hb l z θ v hz⟩
    · rintro ⟨⟨l, z⟩, hl⟩
      obtain ⟨⟨θ, w⟩, hθw⟩ := hΦs (H z)
      obtain ⟨x, hx⟩ := hendc l w hl
      set u : ℝ := 2 * (w : ℝ) - 1 with hu
      obtain ⟨hH0, hH1⟩ := hHc z
      have hv : (H z : EuclideanSpace ℝ (Fin 2)) =
          !₂[u, (2 * (θ : ℝ) - 1) * √(1 - u ^ 2)] := by rw [← hθw]; exact hΦ (θ, w)
      have hz0 : (z : EuclideanSpace ℝ (Fin 2)) 0 = u := by rw [← hH0, hv]; simp
      have habs : |u| ≤ 1 := abs_le.2 ⟨by linarith [w.2.1], by linarith [w.2.2]⟩
      have hsign : ((2 * (l : ℝ) - 1) / 12) = footSign (decide (l = 1)) / 12 := by
        rcases hl with rfl | rfl <;> norm_num [footSign]
      have hxd : x = footDir (decide (l = 1)) u := eq_footDir (norm_nonneg (collC (x, 1))) (by
        rw [hrad, hx, hend l w hl, hsign])
      have hfu : |u| = 1 - f₀ x := by
        rw [hf₀, hx, hend l w hl, max_eq_right]
        · simp; rw [abs_div]; norm_num; ring
        · simp; rw [abs_div]; norm_num; linarith
      have hr : squareR (f x) 1 θ = 1 / 2 + (z : EuclideanSpace ℝ (Fin 2)) 1 /
          √(1 + (z : EuclideanSpace ℝ (Fin 2)) 1 ^ 2) / 6 := by
        have h2 : (2 : ℝ) + f x ≠ 0 := by linarith [(f x).2.1]
        rw [← hH1, hz0, hv, show squareR (f x) 1 θ = (1 + f x * θ) / (2 + f x) by
          rw [squareR]; field_simp; ring, hfr x u θ hfu]
        simp
      show b (l, z) = c (genusFoot (decide (l = 1)) z, 1)
      rw [hb l z θ w hθw.symm, genusFoot, hz0, ← hxd,
        show band (l, w) = coll (x, 1) from hι.1.1 (by rw [hband, hcoll, hx])]
      refine (hedge x 1 θ _ 1 (.inr (.inr (.inl rfl))) ?_ ?_).symm
      · exact hr.trans (congrArg Subtype.val (projIcc_of_mem zero_le_one
          (hr ▸ (hΨb x 1 θ (.inr (.inr (.inl rfl)))).1 ▸ ((Ψ (x, (1, θ))).2.1).2))).symm
      · show max 0 (max (max (1 - 4 * (θ : ℝ)) (4 * (θ : ℝ) - 3)) 1) = 1
        rw [max_eq_right (max_le (by linarith [θ.2.1]) (by linarith [θ.2.2])),
          max_eq_right zero_le_one]
    · rintro ⟨l, z⟩ ⟨a, ha⟩
      obtain ⟨⟨x, ρ, θ'⟩, rfl⟩ := hGs a
      obtain ⟨⟨θ, w⟩, hθw⟩ := hΦs (H z)
      rw [hcG, hb l z θ w hθw.symm] at ha
      have e : collC (x, ρ) = bandC (l, w) := by
        rcases (hq.eq_iff _ _).1 ha with h | ⟨y, hy, hy'⟩
        · rw [← hcoll, ← hband]; exact congrArg ι (Prod.ext_iff.1 h).2
        · rw [← hcoll, ← hband]; exact congrArg ι (hy.trans hy'.symm)
      exact (hmeet x ρ l w e).2
  refine ⟨coll, band, f, c, b, hslab, hcell, hcb, hcoll0,
    fun l w hl => (hband _).trans (hmid l w hl), fun x ρ => ?_, fun l w z => ⟨fun hz => ?_,
      fun hz => ?_⟩⟩
  · have h2 : (0 : ℝ) < 2 + f x := by linarith [(f x).2.1]
    have hm : (ρ : ℝ) / (2 + f x) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ρ.2.1 h2.le,
      (div_le_one h2).2 (by linarith [ρ.2.2, (f x).2.1])⟩
    constructor
    · refine (hq.source_left _).symm.trans (hedge x ρ 0 _ 1 (.inr (.inl rfl)) ?_ ?_).symm
      · rw [projIcc_of_mem _ hm, squareR, Icc.coe_zero, (middleHalf_eq 0).2.2.2.1]
        ring
      · norm_num [squareS]; exact ρ.2.2
    · refine (hq.source_right _).symm.trans (hedge x ρ 1 _ 1 (.inr (.inr (.inr rfl))) ?_ ?_).symm
      · rw [projIcc_of_mem _ ⟨by linarith [hm.2], by linarith [hm.1]⟩, squareR, Icc.coe_one,
          (middleHalf_eq 0).2.2.2.2]
        field_simp
        ring
      · norm_num [squareS]; exact ρ.2.2
  all_goals
    have hn : ‖(z : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      rw [hz, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
      simp [Fin.sum_univ_two, Real.sq_sqrt (show (0 : ℝ) ≤ 1 - (2 * (w : ℝ) - 1) ^ 2 by
        nlinarith [w.2.1, w.2.2])]
  · refine (hb l z 0 w ?_).trans (hq.source_left _)
    rw [hHrim z hn]; exact Subtype.ext (hz.trans (by rw [hΦ]; simp))
  · refine (hb l z 1 w ?_).trans (hq.source_right _)
    rw [hHrim z hn]; exact Subtype.ext (hz.trans (by rw [hΦ]; norm_num))

/-- In a cylinder whiskered before and after the feet are two disjoint embedded planes. -/
theorem genusFoot_whiskered {M P : ClosedOrientedManifold 1} (h : BordismB M circle)
    (l : BordismB circle P) :
    (∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡∂ (1 + 1)) ∞ fun z =>
        glueL _ l (glueR h (BordismB.cylinder circle) (genusFoot i z))) ∧
      Injective (uncurry fun i z =>
        glueL _ l (glueR h (BordismB.cylinder circle) (genusFoot i z))) :=
  ⟨fun i z => ((isLocalDiffeomorph_genusFoot i z).comp _ _
      ((isGluing_glueL_glueR _ _).isLocalDiffeomorphAt_right _
        (genusFoot_notMem_ends i z).1)).comp _ _
      ((isGluing_glueL_glueR _ _).isLocalDiffeomorphAt_left _ fun ⟨p, hp, e⟩ =>
        (genusFoot_notMem_ends i z).2 ⟨p, hp, (isGluing_glueL_glueR _ _).injective_right e⟩),
    fun _ _ e => injective_uncurry_genusFoot ((isGluing_glueL_glueR _ _).injective_right
      ((isGluing_glueL_glueR _ _).injective_left e))⟩

/-- **`ε†`, whiskered by any bordism before and after, is a slab with a solid cylinder both of
whose feet lie in the cylinder.** -/
theorem hasCell_epsilonDagger {J : Model.BuildInput} (hJ : J.IsCircleInput)
    {M P : ClosedOrientedManifold 1} (h : BordismB M circle) (l : BordismB circle P) :
    ∃ d : Bool → EuclideanSpace ℝ (Fin 2) → (glue (glue h (BordismB.cylinder circle)) l).carrier,
      HasCell (Class.hglue (Class.hglue (Class.id h) (classTimeReverse J.epsilon)) (Class.id l))
          handleEnds (footMap d) ∧
        (∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡∂ (1 + 1)) ∞ (d i)) ∧
        Injective (uncurry d) ∧
        ∀ i, ∃ v, d i 0 = glueL _ l (glueR h (BordismB.cylinder circle) v) := by
  obtain ⟨V, q, hV, hq⟩ := hJ.epsilon
  obtain ⟨ι, κ, ⟨-, -, S, ι₀, hS, hSS, -⟩, -⟩ := hJ.circleCells
  obtain rfl := eq_of_heq hSS
  obtain ⟨coll, band, f, c, b, hc, hb, -⟩ := exists_genusCell hS hq
  have h0 : HasCell (classTimeReverse J.epsilon) handleEnds (footMap genusFoot) :=
    ⟨timeReverse V, c, b, (classTimeReverse_mk V).symm.trans (congrArg classTimeReverse hV),
      hc, hb⟩
  obtain ⟨hd, hdi⟩ := genusFoot_whiskered h l
  exact ⟨fun i z => glueL _ l (glueR h _ (genusFoot i z)),
    (h0.hglue_id_left h).hglue_id_right l, hd, hdi, fun i => ⟨_, rfl⟩⟩

end BordismPresentation.Generation

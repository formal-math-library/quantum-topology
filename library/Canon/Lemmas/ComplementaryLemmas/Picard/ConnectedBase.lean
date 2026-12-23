import Canon.Lemmas.ClassicalLanglands.Picard.Descent.ZariskiSite
import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.Translation
import Canon.Lemmas.ClassicalLanglands.Picard.StackSplit.DegreeSplit
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# The degree of a line bundle over a connected base

A line bundle on `X × S`, for a smooth projective curve `X` and a connected scheme `S`, has one
degree on all fibres.

## Main results

* `ComplementaryLemmas.Picard.exists_hasFibreDegree`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open AlgebraicGeometry ClassicalLanglands ClassicalLanglands.Picard

noncomputable section

namespace ComplementaryLemmas.Picard

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- A curve over an algebraically closed field has a rational point. -/
theorem nonempty_unit_hom : Nonempty (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) := by
  have := IsSmoothProjectiveCurve.connectedSpace X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  obtain ⟨x, -, hx⟩ := (isClosed_univ (X := X.left)).exists_closed_singleton Set.univ_nonempty
  exact ⟨Over.homMk (pointOfClosedPoint X.hom x hx) (pointOfClosedPoint_comp X.hom x hx)⟩

/-- Near every point of the base a line bundle has one fibre degree. -/
theorem exists_hasFibreDegree_near {S : Over (Spec (CommRingCat.of k))}
    (L : (X ⊗ S).left.LineBundle) (q : S.left) :
    ∃ (U : Over (Spec (CommRingCat.of k))) (j : U ⟶ S) (d : ℤ),
      IsOpenImmersion j.left ∧ q ∈ Set.range j.left ∧
        HasFibreDegree ((Scheme.Modules.pullback (X ◁ j).left).obj L.1) d := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨x⟩ := nonempty_unit_hom (X := X)
  obtain ⟨M, hM, h⟩ := classOf_spec x (surjective_app_snd_left x) L
  obtain ⟨U, j, d, hj, hq, hd⟩ := C.exists_hasFibreDegree_near x M q
  exact ⟨U, j, d, hj, hq, hd.of_isLocallyIsoOverBase (h.pullback j)⟩

/-- **Over a connected base a line bundle has one degree on all fibres.** -/
theorem exists_hasFibreDegree {S : Over (Spec (CommRingCat.of k))} [ConnectedSpace S.left]
    (L : (X ⊗ S).left.LineBundle) : ∃ d, HasFibreDegree L.1 d := by
  choose U j d hj hq hd using exists_hasFibreDegree_near L
  -- a point with values in a field has the degree of each neighbourhood that contains it
  have key (K : Type u) [Field K] (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k))
      (s : Over.mk b ⟶ S) (q : S.left) (h : s.left (IsLocalRing.closedPoint K) ∈ Set.range (j q).left) :
      Scheme.Modules.HasLineDegree (snd X (Over.mk b)).left
        ((Scheme.Modules.pullback (X ◁ s).left).obj L.1) (d q) := by
    have : Subsingleton (Over.mk b).left := inferInstanceAs (Subsingleton (Spec (CommRingCat.of K)))
    have hs : Set.range s.left ⊆ Set.range (j q).left := by
      rintro _ ⟨p, rfl⟩
      rwa [Subsingleton.elim p (IsLocalRing.closedPoint K)]
    let a : Over.mk b ⟶ U q := Over.homMk (IsOpenImmersion.lift (j q).left s.left hs) (by
      rw [← Over.w (j q), IsOpenImmersion.lift_fac_assoc, Over.w s])
    have ha : a ≫ j q = s := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ hs)
    have := (hd q K b a).of_iso (pullbackWhiskerIso a (j q) L.1)
    rwa [ha] at this
  have hconst : IsLocallyConstant d := (IsLocallyConstant.iff_exists_open _).2 fun q ↦
    ⟨Set.range (j q).left, (j q).left.isOpenEmbedding.isOpen_range, hq q, fun q' hq' ↦ by
      let s : Over.mk (S.left.fromSpecResidueField q' ≫ S.hom) ⟶ S :=
        Over.homMk (S.left.fromSpecResidueField q') rfl
      have hs : s.left (IsLocalRing.closedPoint (S.left.residueField q')) = q' :=
        S.left.fromSpecResidueField_apply q' _
      exact Scheme.Modules.HasLineDegree.eq (L.2.pullback _)
        (key _ _ s q' (hs.symm ▸ hq q')) (key _ _ s q (hs.symm ▸ hq'))⟩
  obtain ⟨q₀⟩ := (inferInstance : Nonempty S.left)
  refine ⟨d q₀, fun K _ b s ↦ ?_⟩
  rw [hconst.apply_eq_of_preconnectedSpace q₀ (s.left (IsLocalRing.closedPoint K))]
  exact key K b s _ (hq _)

end ComplementaryLemmas.Picard

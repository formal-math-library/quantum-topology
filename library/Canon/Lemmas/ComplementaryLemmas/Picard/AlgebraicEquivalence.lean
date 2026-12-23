import Canon.AlgebraicGeometry.Picard.Relative
import Canon.Lemmas.ComplementaryLemmas.Picard.UniversalBundle
import Canon.Lemmas.ClassicalLanglands.Curve.Square.Integral

/-!
# Algebraic equivalence of line bundles on a curve

Two line bundles on a smooth projective curve are algebraically equivalent exactly when they have
the same degree: the degree is constant in connected families, and all line bundles of one degree
are members of a connected family.

## Main results

* `ComplementaryLemmas.Picard.algebraicallyEquivalent_iff`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open AlgebraicGeometry

noncomputable section

namespace ComplementaryLemmas.Picard

variable {k : Type u} [Field k] [IsAlgClosed k] {Y : Scheme.{u}} (π : Y ⟶ Spec (CommRingCat.of k))
  [IsSmoothProjectiveCurve π] {Ω : Type u} [Field Ω]
  (x : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of k))

/-- Isomorphic line bundles are those with one class. -/
theorem pic_mk_eq_mk_iff {Z : Scheme.{u}} {L M : Z.Modules} {hL : L.IsInvertible}
    {hM : M.IsInvertible} : Scheme.Pic.mk L hL = Scheme.Pic.mk M hM ↔ Nonempty (L ≅ M) :=
  ⟨fun h => (Quotient.exact h).map (ObjectProperty.ι _).mapIso,
    fun ⟨e⟩ => Quotient.sound ⟨ObjectProperty.isoMk _ e⟩⟩

/-- Over the spectrum of a field every line bundle has a degree. -/
theorem exists_hasFibreDegree_exchanged {L : (Limits.pullback x π).Modules} (hL : L.IsInvertible) :
    ∃ d, HasFibreDegree (exchanged π (Over.mk x) L) d := by
  have : IsSmoothProjectiveCurve (Over.mk π).hom := ‹_›
  have : ConnectedSpace (Over.mk x).left := inferInstanceAs (ConnectedSpace (PrimeSpectrum Ω))
  exact exists_hasFibreDegree (X := Over.mk π) ⟨_, hL.pullback (exchange π (Over.mk x))⟩

omit [IsAlgClosed k] [IsSmoothProjectiveCurve π] in
/-- The degree is unique. -/
theorem eq_of_hasFibreDegree_exchanged {L : (Limits.pullback x π).Modules} (hL : L.IsInvertible)
    {d e : ℤ} (hd : HasFibreDegree (exchanged π (Over.mk x) L) d)
    (he : HasFibreDegree (exchanged π (Over.mk x) L) e) : d = e :=
  hd.eq (hL.pullback _) (IsLocalRing.closedPoint Ω) he

/-- **Algebraically equivalent line bundles** have the same degree. -/
theorem hasFibreDegree_iff_of_algebraicallyEquivalent {L M : (Limits.pullback x π).Modules}
    {hL : L.IsInvertible} {hM : M.IsInvertible}
    (h : AlgebraicallyEquivalent π x (Scheme.Pic.mk L hL) (Scheme.Pic.mk M hM)) {d : ℤ} :
    HasFibreDegree (exchanged π (Over.mk x) L) d ↔
      HasFibreDegree (exchanged π (Over.mk x) M) d := by
  let Deg (c : π.relativePicPresheaf.obj (op (Over.mk x))) : Prop :=
    ∃ L hL, c = Scheme.Pic.mk L hL ∧ HasFibreDegree (exchanged π (Over.mk x) L) d
  have deg {M : (Limits.pullback x π).Modules} (hM : M.IsInvertible) :
      Deg (Scheme.Pic.mk M hM) ↔ HasFibreDegree (exchanged π (Over.mk x) M) d := by
    refine ⟨?_, fun h => ⟨M, hM, rfl, h⟩⟩
    rintro ⟨L, hL, h, hd⟩
    obtain ⟨e⟩ := pic_mk_eq_mk_iff.1 h
    exact hd.of_iso ((Scheme.Modules.pullback _).mapIso e.symm)
  rw [← deg hL, ← deg hM]
  generalize (Scheme.Pic.mk L hL : π.relativePicPresheaf.obj (op (Over.mk x))) = c at h
  generalize (Scheme.Pic.mk M hM : π.relativePicPresheaf.obj (op (Over.mk x))) = c' at h
  induction h with
  | rel c c' h =>
    obtain ⟨T, p, s, t, N, hT, -, -, -, -, rfl, rfl⟩ := h
    obtain ⟨⟨N, hN⟩, rfl⟩ := Quotient.exists_rep N
    have : ConnectedSpace (Over.mk (p ≫ x)).left := hT
    obtain ⟨e, he⟩ := exists_hasFibreDegree_members π (T := Over.mk (p ≫ x)) hN
    have key (s : Over.mk x ⟶ Over.mk (p ≫ x)) :
        Deg (π.relativePicPresheaf.map s.op (Scheme.Pic.mk N hN)) ↔ d = e :=
      (deg (hN.pullback (baseMap π s))).trans
        ⟨fun h => eq_of_hasFibreDegree_exchanged π x (hN.pullback _) h (he s), fun h => h ▸ he s⟩
    exact (key s).trans (key t).symm
  | refl c => rfl
  | symm c c' _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

/-- **Algebraic equivalence** of line bundles on a smooth projective curve is equality of the
degrees. -/
theorem algebraicallyEquivalent_iff {L M : (Limits.pullback x π).Modules} (hL : L.IsInvertible)
    (hM : M.IsInvertible) :
    AlgebraicallyEquivalent π x (Scheme.Pic.mk L hL) (Scheme.Pic.mk M hM) ↔
      ∃ d, HasFibreDegree (exchanged π (Over.mk x) L) d ∧
        HasFibreDegree (exchanged π (Over.mk x) M) d := by
  refine ⟨fun h => ?_, fun ⟨d, hd, hd'⟩ => ?_⟩
  · obtain ⟨d, hd⟩ := exists_hasFibreDegree_exchanged π x hL
    exact ⟨d, hd, (hasFibreDegree_iff_of_algebraicallyEquivalent π x h).1 hd⟩
  obtain ⟨P, N, _, _, hN, hP⟩ := exists_family π d
  obtain ⟨a, ⟨ea⟩⟩ := hP x hL hd
  obtain ⟨b, ⟨eb⟩⟩ := hP x hM hd'
  let c : π.relativePicPresheaf.obj (op P) := Scheme.Pic.mk N hN
  have ha : π.relativePicPresheaf.map a.op c = Scheme.Pic.mk L hL :=
    pic_mk_eq_mk_iff (hL := hN.pullback (baseMap π a)).2 ⟨ea⟩
  have hb : π.relativePicPresheaf.map b.op c = Scheme.Pic.mk M hM :=
    pic_mk_eq_mk_iff (hL := hN.pullback (baseMap π b)).2 ⟨eb⟩
  -- the family over the product of the base with the field
  have : ConnectedSpace (Over.mk x).left := inferInstanceAs (ConnectedSpace (PrimeSpectrum Ω))
  let T : Over (Spec (CommRingCat.of k)) := Over.mk ((snd P (Over.mk x)).left ≫ x)
  let q : T ⟶ P := Over.homMk (fst P (Over.mk x)).left
    ((Over.w (fst P (Over.mk x))).trans (Over.w (snd P (Over.mk x))).symm)
  have hs (b : Over.mk x ⟶ P) : (lift b (𝟙 (Over.mk x))).left ≫ (snd P (Over.mk x)).left = 𝟙 _ :=
    (Over.comp_left _ _ _ _ _).symm.trans (congrArg (·.left) (lift_snd b (𝟙 _)))
  let s (b : Over.mk x ⟶ P) : Over.mk x ⟶ T := Over.homMk (lift b (𝟙 (Over.mk x))).left
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ x) (hs b)).trans (Category.id_comp x)))
  have member (b : Over.mk x ⟶ P) : π.relativePicPresheaf.map (s b).op
      (π.relativePicPresheaf.map q.op c) = π.relativePicPresheaf.map b.op c := by
    have h : s b ≫ q = b := Over.OverMorphism.ext
      ((Over.comp_left _ _ _ _ _).symm.trans (congrArg (·.left) (lift_fst b (𝟙 _))))
    rw [← Functor.map_comp_apply, ← op_comp, h]
  exact .rel _ _ ⟨_, (snd P (Over.mk x)).left, s a, s b, π.relativePicPresheaf.map q.op c,
    connectedSpace_pullback_of_isAlgClosed P.hom x,
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd P.hom x)),
    inferInstanceAs (QuasiCompact (Limits.pullback.snd P.hom x)), hs a, hs b,
    (member a).trans ha, (member b).trans hb⟩

end ComplementaryLemmas.Picard

end

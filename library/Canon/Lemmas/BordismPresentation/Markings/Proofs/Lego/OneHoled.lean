/-
Standard markings which agree outside a one-holed torus are joined by elementary moves.
-/
import Canon.Lemmas.BordismPresentation.Markings.Lego.PieceCases
import Canon.Lemmas.BordismPresentation.Markings.Lego.SeamLoop
import Canon.Lemmas.BordismPresentation.Markings.Proofs.Lego.PointSlide
import Canon.Lemmas.BordismPresentation.Markings.PieceType.Essential
import Canon.Lemmas.BordismPresentation.Markings.Lego.Joined

/-!
# One-holed tori

Let the standard marking `M` have the curve `c` inside a one-holed torus `U`, and let `b` be the
seam which closes up across `c`.  The twist about `c` is a twist move, and the product of the
twists about `c`, `b`, `c` is an S-move by definition, so both twists keep the component of `M`.
Products of their powers carry `c`, up to an isotopy supported in `U`, to every essential curve
of `U`.  After sliding the point the image of `M` has the curves and points of any given standard
marking which agrees with `M` outside `U`.

## Main results

* `BordismPresentation.Markings.twists_mem_joinGroup`: the two twists keep the component.
* `BordismPresentation.Markings.isLocallyJoined_oneHoled_of_orbit`: the one-holed torus.
-/

open scoped Manifold ContDiff
open Set Surface

noncomputable section

namespace BordismPresentation.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {M N : Marking X} {U c : Set S}

/-- An isotopy represents the trivial mapping class. -/
theorem mk_eq_one_of_isIsotopy {k : homeoGroup X.orientation (∅ : Set S)}
    (hk : IsIsotopy k) : HomeoMod.mk k = 1 := by
  refine (QuotientGroup.eq_one_iff k).2 (Homeomorph.mem_isotopicToOne.2 ?_)
  refine Homeomorph.IsotopicThrough.symm ?_
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 (Homeomorph.IsotopicThrough.symm hk)
  choose g hg hgF using hF
  have hg0 : g 0 = 1 := Homeomorph.ext fun x => by rw [hgF 0 x, h0]
  have hmem : ∀ t, g t ∈ homeoGroup X.orientation (∅ : Set S) := fun t =>
    Surface.mem_homeoGroup_of_isotopy (F := g)
      (by convert F.continuous using 1; exact funext fun p => hgF p.1 p.2) hg0 hg t
  exact Homeomorph.isotopicThrough_iff.2 ⟨F, h0, h1, fun t => ⟨g t, hmem t, hgF t⟩⟩

/-- The twists about the curve of a one-holed torus and about the seam closing up across it keep
the component of the marking: the first is a twist move, the product in an S-move the second. -/
theorem twists_mem_joinGroup (hM : M.IsStandard) (hc : c ∈ M.curves) {φ : ℂ → S}
    (hφ : M.IsStandardChart φ) (hh : ∀ a ∈ Planar.pantsHoles, φ '' Planar.holeCircle a = c)
    {tc tb : homeoGroup X.orientation (∅ : Set S)}
    (htc : IsLeftDehnTwist X.orientation c (HomeoMod.mk tc))
    (htb : IsLeftDehnTwist X.orientation (φ '' Planar.longitude) (HomeoMod.mk tb)) :
    tc ∈ joinGroup hM ∧ tb ∈ joinGroup hM := by
  have h1 : tc ∈ joinGroup hM := IsJoined.of_move hM (isStandard_imageMarking tc hM)
    (.inl ⟨c, tc, .inl hc, htc, isImage_imageMarking tc M⟩)
  have h2 : (tc * tb * tc)⁻¹ ∈ joinGroup hM := IsJoined.of_move hM (isStandard_imageMarking _ hM)
    (.inr (.inr (.inr ⟨c, hc, φ, hφ, hh, tc, tb, tc * tb * tc, htc, htb, rfl,
      by simpa using (isImage_imageMarking (tc * tb * tc)⁻¹ M).symm⟩)))
  refine ⟨h1, ?_⟩
  simpa [mul_assoc] using mul_mem (mul_mem (inv_mem h1) (inv_mem h2)) (inv_mem h1)

/-- **One-holed tori.**  If twists about two curves crossing once move any curve of a one-holed
torus to any other, standard markings which agree outside a one-holed torus are joined. -/
theorem isLocallyJoined_oneHoled_of_orbit
    (hsame : ∀ A B : Marking X, A.IsStandard → B.IsStandard → A.curves = B.curves →
      A.points = B.points → IsJoined A B)
    (horb : ∀ U c b : Set S, IsOpen U → Disjoint U (I.boundary S) → IsOfType ↥U 1 0 1 →
      IsSimpleClosedCurve c → IsSimpleClosedCurve b → c ⊆ U → b ⊆ U → CrossOnce c b →
      ∃ tc tb : homeoGroup X.orientation (∅ : Set S),
        IsLeftDehnTwist X.orientation c (HomeoMod.mk tc) ∧
        IsLeftDehnTwist X.orientation b (HomeoMod.mk tb) ∧
        (∀ x ∉ U, (tc : S ≃ₜ S) x = x) ∧ (∀ x ∉ U, (tb : S ≃ₜ S) x = x) ∧
        ∀ d ⊆ U, IsEssentialCurve (Subtype.val ⁻¹' d : Set ↥U) →
          ∃ k w : homeoGroup X.orientation (∅ : Set S),
            w ∈ Subgroup.closure {tc, tb} ∧ IsIsotopy k ∧ (∀ x ∉ U, (k : S ≃ₜ S) x = x) ∧
              ((k * w : homeoGroup X.orientation (∅ : Set S)) : S ≃ₜ S) '' c = d) :
    IsLocallyJoined X fun U => IsOfType ↥U 1 0 1 := by
  intro U M N hT hM hN hMN
  obtain ⟨c, φ, hinner, hφ, hφU, hh⟩ := exists_isStandardChart_of_oneHoled hMN.1 hT hM
  obtain ⟨d, -, hinner', -⟩ := exists_isStandardChart_of_oneHoled hMN.2.1 hT hN
  obtain ⟨hc, hcU⟩ : c ∈ inner M U := hinner.symm.subset rfl
  obtain ⟨hd, hdU⟩ : d ∈ inner N U := hinner'.symm.subset rfl
  set b := φ '' Planar.longitude with hb
  have hV := subsingleton_points_inter hc
  have hbU : b ⊆ U := (image_longitude_subset hφ.1 hh hV).trans (union_subset hφU hcU)
  obtain ⟨tc, tb, htc, htb, hfc, hfb, horbit⟩ := horb U c b (isOpen_of_isAdapted hMN.1)
    (disjoint_left.2 fun x hx => notMem_boundary_of_isAdapted hMN.1 hx) hT
    (M.isSimpleClosedCurve c hc) (isSimpleClosedCurve_longitude hc hφ.1 hh hV) hcU hbU
    (crossOnce_longitude hc hφ.1 hh hV)
  obtain ⟨htcM, htbM⟩ := twists_mem_joinGroup hM hc hφ hh htc htb
  obtain ⟨k, w, hw, hk, hfk, himg⟩ :=
    horbit d hdU (isEssentialCurve_of_mem_inner hMN.2.1 ⟨hd, hdU⟩)
  set g := k * w with hg
  have hgM : g ∈ joinGroup hM :=
    mul_mem (mem_joinGroup_of_mk_eq (one_mem _) (mk_eq_one_of_isIsotopy hk).symm)
      ((Subgroup.closure_le _).2 (by rintro _ (rfl | rfl) <;> assumption) hw)
  have hfix : ∀ x ∉ U, (g : S ≃ₜ S) x = x := by
    have hwx : ∀ x ∉ U, (w : S ≃ₜ S) x = x := by
      clear himg hg hgM g
      induction hw using Subgroup.closure_induction with
      | mem y hy => rcases hy with rfl | rfl <;> assumption
      | one => exact fun _ _ => rfl
      | mul y z _ _ hy hz =>
        intro x hx
        show (y : S ≃ₜ S) ((z : S ≃ₜ S) x) = x
        rw [hz x hx, hy x hx]
      | inv y _ hy =>
        intro x hx
        exact (y : S ≃ₜ S).symm_apply_eq.2 (hy x hx).symm
    intro x hx
    show (k : S ≃ₜ S) ((w : S ≃ₜ S) x) = x
    rw [hwx x hx, hfk x hx]
  -- curves of the image
  set M' := imageMarking g M with hM'
  have hout : ∀ (A : Marking X), A.IsAdapted U → ∀ e ∈ A.curves, ¬ e ⊆ U → Disjoint e U :=
    fun A hA e he h => (curve_subset_or_disjoint hA he).resolve_left h
  have hfixc : ∀ e ∈ M.curves, ¬ e ⊆ U → (g : S ≃ₜ S) '' e = e := fun e he h =>
    (image_congr fun x hx => hfix x (disjoint_left.1 (hout M hMN.1 e he h) hx)).trans (image_id' e)
  have hout_iff : ∀ e, ¬ e ⊆ U → (e ∈ M.curves ↔ e ∈ N.curves) := fun e h =>
    ⟨fun he => ((Set.ext_iff.1 hMN.2.2.1 e).1 ⟨he, h⟩).1,
      fun he => ((Set.ext_iff.1 hMN.2.2.1 e).2 ⟨he, h⟩).1⟩
  have hcur : M'.curves = N.curves := by
    ext e
    constructor
    · rintro ⟨e', he', rfl⟩
      show (g : S ≃ₜ S) '' e' ∈ N.curves
      by_cases hU' : e' ⊆ U
      · obtain rfl : e' = c := hinner.subset ⟨he', hU'⟩
        rwa [himg]
      · rw [hfixc e' he' hU']
        exact (hout_iff e' hU').1 he'
    · intro he
      by_cases hU' : e ⊆ U
      · obtain rfl : e = d := hinner'.subset ⟨he, hU'⟩
        exact ⟨c, hc, himg⟩
      · exact ⟨e, (hout_iff e hU').2 he, hfixc e ((hout_iff e hU').2 he) hU'⟩
  -- slide the point
  obtain ⟨q, ⟨hq, hqd⟩, -⟩ := N.existsUnique_point d hd
  obtain ⟨h, hh', hhd, hhp, hhf⟩ := exists_pointSlide M' (hcur.symm ▸ hd) hqd
  set M'' := imageMarking h M' with hM''
  have hstd : M''.IsStandard := isStandard_imageMarking h (isStandard_imageMarking g hM)
  have hhc : ∀ e ∈ M'.curves, (h : S ≃ₜ S) '' e = e := fun e he => by
    by_cases hed : e = d
    · rw [hed, hhd]
    · exact (image_congr fun x hx => hhf e he hed x hx).trans (image_id' e)
  have hcur' : M''.curves = N.curves := by
    show (fun e => (h : S ≃ₜ S) '' e) '' M'.curves = _
    rw [image_congr hhc, image_id', hcur]
  have hpts : M''.points = N.points := by
    have hsub : M''.points ⊆ N.points := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨e, he, hxe⟩ := M'.points_subset hx
      by_cases hed : e = d
      · rwa [hhp x hx (hed ▸ hxe)]
      rw [hhf e he hed x hxe]
      have heU : ¬ e ⊆ U := fun h0 => hed (hinner'.subset ⟨hcur ▸ he, h0⟩)
      have heU' := hout N hMN.2.1 e (hcur ▸ he) heU
      obtain ⟨y, hy, rfl⟩ := hx
      have hyU : y ∉ U := fun hyU => by
        obtain ⟨f, hf, hyf⟩ := M.points_subset hy
        have hfU : f ⊆ U := by
          by_contra hn
          exact disjoint_left.1 (hout M hMN.1 f hf hn) hyf hyU
        obtain rfl : f = c := hinner.subset ⟨hf, hfU⟩
        exact disjoint_left.1 heU' hxe (hdU (himg.subset (mem_image_of_mem _ hyf)))
      rw [hfix y hyU]
      exact ((Set.ext_iff.1 hMN.2.2.2.1 y).1 ⟨hy, hyU⟩).1
    refine hsub.antisymm fun x hx => ?_
    obtain ⟨e, he, hxe⟩ := N.points_subset hx
    obtain ⟨y, ⟨hy, hye⟩, -⟩ := M''.existsUnique_point e (hcur'.symm ▸ he)
    obtain rfl := (N.existsUnique_point e he).unique ⟨hx, hxe⟩ ⟨hsub hy, hye⟩
    exact hy
  exact (hgM.trans (IsJoined.of_toClass_eq (isStandard_imageMarking g hM)
    (toClass_imageMarking hh' M').symm)).trans (hsame M'' N hstd hN hcur' hpts)

end BordismPresentation.Markings

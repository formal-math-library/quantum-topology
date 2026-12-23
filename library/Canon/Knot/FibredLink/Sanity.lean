/-
Tests for fibred oriented links of the 3-sphere.
-/
import Canon.Knot.FibredLink
import Canon.Lemmas.Knot.HopfOpenBook
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.NonFibred
import Canon.Lemmas.Knot.SphereFlatBand
import Canon.Lemmas.Knot.TorusLinkNotFibred

/-!
# Tests for fibred links

* The unknot is fibred, by the pages of the open book of the great circle, and so is the Hopf
  link of two great circles, by the open book whose pages are annuli.
* A fibred link with one component is a fibred knot, and some knot is not fibred.
* Some link with two components is not fibred: the torus link of type `(2, 4)` with one strand
  running back.
* The band between two circles of a great 2-sphere is an oriented surface of its boundary, and is
  none of the link with one of the circles turned round: the directions of the components matter.
* Reversing every component changes nothing.
-/

namespace Knot.FibredLinkSanity

open scoped Manifold ContDiff
open Metric Set

/-- Every page of the open book is an oriented surface with boundary the great circle. -/
theorem isOrientedSurface_page (θ : Circle) :
    Link.IsFibred.IsOrientedSurface Knot.unknot.toSphere (OpenBook.page θ) := by
  obtain ⟨hg, hs, he⟩ := OpenBook.isSeifertSurface_page θ
  refine ⟨hg, hs, he, fun _ => OpenBook.pt 0 (Complex.I * θ), contDiff_const,
    fun x hx => ⟨?_, ?_⟩, fun γ w hγ hw => OpenBook.page_velocity θ hγ hw⟩
  · have h := OpenBook.norm_pt_sq 0 (Complex.I * θ)
    rw [norm_zero, norm_mul, Complex.norm_I, Circle.norm_coe] at h
    nlinarith [norm_nonneg (OpenBook.pt 0 (Complex.I * θ))]
  · obtain ⟨r, -, hxr⟩ := hx
    have h2 : (x : EuclideanSpace ℝ (Fin 4)) 2 = r * (θ : ℂ).re := by
      simpa using congrArg Complex.re hxr
    have h3 : (x : EuclideanSpace ℝ (Fin 4)) 3 = r * (θ : ℂ).im := by
      simpa using congrArg Complex.im hxr
    simp [PiLp.inner_apply, Fin.sum_univ_four, OpenBook.pt, h2, h3]
    ring

/-- The unknot is fibred. -/
theorem isFibred_unknot : Knot.unknot.toSphere.IsFibred := by
  refine ⟨OpenBook.unknotProj, OpenBook.exists_trivialization_unknotProj, fun z => ?_⟩
  rw [OpenBook.closure_image_unknotProj_fibre]
  exact isOrientedSurface_page z

/-- A fibred link with one component is a fibred knot. -/
theorem isKnotFibred_of_isFibred {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : K.IsFibred) : Knot.IsFibred K :=
  h.elim fun p hp => ⟨p, hp.1, fun z => ⟨(hp.2 z).1, (hp.2 z).2.1, (hp.2 z).2.2.1⟩⟩

/-- Some knot of the 3-sphere is not fibred. -/
theorem exists_not_isFibred :
    ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, ¬ K.IsFibred :=
  Knot.exists_not_isFibred.imp fun _ hK h => hK (isKnotFibred_of_isFibred h)

/-- Some link with two components is not fibred. -/
theorem exists_two_components_not_isFibred :
    ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2, ¬ K.IsFibred :=
  TorusLink.exists_two_components_not_isFibred.elim fun K hK => ⟨K.toSphere, hK⟩

/-- The Hopf link of two great circles, both counterclockwise, is fibred, with annuli as fibres. -/
theorem isFibred_hopf : (HopfBook.link 1).IsFibred :=
  ⟨HopfBook.proj 1, HopfBook.exists_trivialization 1, fun θ => by
    rw [HopfBook.closure_image_fibre]
    exact ⟨⟨0, HopfBook.isOfType_page θ⟩, fun _ hp => HopfBook.isSurfaceAt_page 1 θ hp,
      fun _ hp => HopfBook.isSurfaceWithEdgeAt_page 1 θ hp, HopfBook.normal θ,
      HopfBook.contDiff_normal θ, fun _ hx => HopfBook.norm_normal hx, fun γ w hγ hw =>
        ⟨(HopfBook.inner_normal_eq_zero hγ hw).1, fun i t h => by
          have h' := HopfBook.det_nonneg 1 hγ hw i t h
          simp only [Units.val_one, Int.cast_one, ite_self, one_mul] at h'
          exact h'⟩⟩⟩

/-- The band is an oriented surface with boundary its two circles, directed as its boundary. -/
theorem isOrientedSurface_flatBand :
    Link.IsFibred.IsOrientedSurface annulusLink.toSphere flatBand :=
  ⟨⟨0, isOfType_flatBand⟩, fun _ hp => isSurfaceAt_flatBand hp,
    fun _ hp => isSurfaceWithEdgeAt_flatBand hp,
    fun _ => EuclideanSpace.single (2 : Fin 4) (1 : ℝ), contDiff_const,
    fun x hx => ⟨by simp, by simp [EuclideanSpace.inner_single_left, (mem_flatBand_iff.1 hx).1]⟩,
    fun _ _ hγ hw => det_flatBand hγ hw⟩

/-- With one circle turned round the same band is no oriented surface of the link: the directions
of the components are part of the condition. -/
theorem not_isOrientedSurface_flatBand_mixed :
    ¬ Link.IsFibred.IsOrientedSurface mixedBandLink flatBand := by
  rintro ⟨-, -, -, ν, hν, hu, ho⟩
  exact false_of_normal_flatBand ν hν.continuous hu ho

/-- An oriented surface of a link is one of the reversed link. -/
theorem isOrientedSurface_reverse {n : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : Link.IsFibred.IsOrientedSurface L F) :
    Link.IsFibred.IsOrientedSurface L.reverse F := by
  obtain ⟨hg, hs, he, ν, hν, hu, ho⟩ := h
  have hc : L.reverse.carrier = L.carrier := Link.carrier_reorient _ _
  refine ⟨hg, by rw [hc]; exact hs, by rw [hc]; exact he, fun x => -ν x, hν.neg,
    fun x hx => ⟨by rw [norm_neg]; exact (hu x hx).1,
      by rw [inner_neg_left, (hu x hx).2, neg_zero]⟩,
    fun γ w hγ hw => ⟨by rw [inner_neg_left, (ho γ w hγ hw).1, neg_zero], fun i t h0 => ?_⟩⟩
  have hd := (ho γ w hγ hw).2 i (-t) h0
  have hv : deriv (fun s => (L.reverse i s : EuclideanSpace ℝ (Fin 4))) t =
      -deriv (fun s => (L i s : EuclideanSpace ℝ (Fin 4))) (-t) :=
    deriv_comp_neg (f := fun s => (L i s : EuclideanSpace ℝ (Fin 4))) t
  rw [hv]
  refine hd.trans_eq ?_
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

/-- Reversing every component changes nothing. -/
theorem isFibred_reverse_iff {n : ℕ} (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    L.reverse.IsFibred ↔ L.IsFibred := by
  have key : ∀ M : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
      M.IsFibred → M.reverse.IsFibred := fun M h => by
    have hc : M.reverse.carrier = M.carrier := Link.carrier_reorient _ _
    obtain ⟨p, hp, hF⟩ := h
    unfold Link.IsFibred
    rw [hc]
    exact ⟨p, hp, fun z => isOrientedSurface_reverse (hF z)⟩
  refine ⟨fun h => ?_, key L⟩
  have := key _ h
  rwa [Link.reverse_reverse] at this

end Knot.FibredLinkSanity

/-
Isotopies of bordisms which fix the ends, and their images in larger surfaces.
-/
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.HalvedIsotopy
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.InteriorPieces
import Canon.Lemmas.BordismPresentation.Model.Rigidity.HalfPieces
import Canon.Lemmas.Surface.Intersection

/-!
# Isotopies which fix the ends

An isotopy of a bordism which fixes its ends extends by the identity over any piece inclusion of
the bordism into a larger one, so isotopic sets have isotopic images.  This fails for isotopies
which only carry the ends to themselves.

## Main definitions

* `BordismPresentation.Generation.IsotopicFixingEnds S K K'`: `K` moves to `K'` through
  homeomorphisms of `S` which fix the ends.

## Main results

* `IsotopicFixingEnds.symm`, `trans`: an equivalence.
* `IsotopicFixingEnds.of_family`: preimages under a family of maps which fixes the ends.
* `IsInteriorPiece.isotopicWithCompactSupport_image`: images under an inclusion of a piece.
-/

open Set Function Topology BordismB
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace BordismPresentation.Generation

open Rigidity (endsSet)

variable {m : ℕ} {M N M' N' : ClosedOrientedManifold m} {S T : BordismB M N}

/-- Two sets of points of a bordism differ by an isotopy which fixes the ends. -/
def IsotopicFixingEnds (S : BordismB M N) (K K' : Set S.carrier) : Prop :=
  ∃ h : I → S.carrier ≃ₜ S.carrier, Continuous (fun q : I × S.carrier => h q.1 q.2) ∧
    h 0 = Homeomorph.refl S.carrier ∧ (∀ s, ∀ x ∈ endsSet S, h s x = x) ∧ h 1 '' K = K'

namespace IsotopicFixingEnds

variable {K K' K'' : Set S.carrier}

/-- Two isotopies, each at the same time. -/
theorem trans (h : IsotopicFixingEnds S K K') (h' : IsotopicFixingEnds S K' K'') :
    IsotopicFixingEnds S K K'' := by
  obtain ⟨f, hf, hf0, hfe, rfl⟩ := h
  obtain ⟨g, hg, hg0, hge, rfl⟩ := h'
  refine ⟨fun s => (f s).trans (g s), hg.comp (continuous_fst.prodMk hf), ?_,
    fun s x hx => (congrArg (g s) (hfe s x hx)).trans (hge s x hx), image_comp (g 1) (f 1) K⟩
  ext x
  simp [hf0, hg0]

/-- The inverse isotopy. -/
theorem symm (h : IsotopicFixingEnds S K K') : IsotopicFixingEnds S K' K := by
  obtain ⟨f, hf, hf0, hfe, rfl⟩ := h
  let e : I × S.carrier ≃ I × S.carrier :=
    ⟨fun q => (q.1, f q.1 q.2), fun q => (q.1, (f q.1).symm q.2),
      fun q => Prod.ext rfl ((f q.1).symm_apply_apply q.2),
      fun q => Prod.ext rfl ((f q.1).apply_symm_apply q.2)⟩
  let E : I × S.carrier ≃ₜ I × S.carrier :=
    (show Continuous e from continuous_fst.prodMk hf).homeoOfEquivCompactToT2
  refine ⟨fun s => (f s).symm, continuous_snd.comp E.symm.continuous, ?_,
    fun s x hx => (congrArg (f s).symm (hfe s x hx)).symm.trans ((f s).symm_apply_apply x),
    (f 1).symm_image_image K⟩
  ext x
  simp [hf0]

/-- A family of bijections which all act alike on the ends pulls a set back, at its two ends, to
isotopic copies. -/
theorem of_family {M₁ N₁ : ClosedOrientedManifold m} {U : BordismB M₁ N₁}
    (G : I → S.carrier → U.carrier) (hG : Continuous fun q : I × S.carrier => G q.1 q.2)
    (hb : ∀ s, Bijective (G s)) (hfix : ∀ s, ∀ x ∈ endsSet S, G s x = G 0 x)
    (L : Set U.carrier) : IsotopicFixingEnds S (G 0 ⁻¹' L) (G 1 ⁻¹' L) := by
  let R : ∀ s, S.carrier ≃ U.carrier := fun s => Equiv.ofBijective (G s) (hb s)
  let e : I × S.carrier ≃ I × U.carrier :=
    ⟨fun q => (q.1, G q.1 q.2), fun q => (q.1, (R q.1).symm q.2),
      fun q => Prod.ext rfl ((R q.1).symm_apply_apply q.2),
      fun q => Prod.ext rfl ((R q.1).apply_symm_apply q.2)⟩
  let E : I × S.carrier ≃ₜ I × U.carrier :=
    (show Continuous e from continuous_fst.prodMk hG).homeoOfEquivCompactToT2
  let k : I → S.carrier ≃ S.carrier := fun s => (R 0).trans (R s).symm
  have hk : Continuous fun q : I × S.carrier => k q.1 q.2 :=
    continuous_snd.comp (E.symm.continuous.comp
      (continuous_fst.prodMk (hG.comp (continuous_const.prodMk continuous_snd))))
  refine ⟨fun s => (show Continuous (k s) from
    hk.comp (Continuous.prodMk_right s)).homeoOfEquivCompactToT2, hk, ?_, fun s x hx => ?_, ?_⟩
  · ext x
    exact (R 0).symm_apply_apply x
  · exact (congrArg (R s).symm (hfix s x hx).symm).trans ((R s).symm_apply_apply x)
  · refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      show R 1 ((R 1).symm (R 0 x)) ∈ L
      rw [(R 1).apply_symm_apply]
      exact hx
    · refine ⟨(R 0).symm (R 1 y), ?_, ?_⟩
      · show R 0 ((R 0).symm (R 1 y)) ∈ L
        rw [(R 0).apply_symm_apply]
        exact hy
      · show (R 1).symm (R 0 ((R 0).symm (R 1 y))) = y
        rw [(R 0).apply_symm_apply, (R 1).symm_apply_apply]

end IsotopicFixingEnds

/-- **Images in a larger surface.**  Sets which differ by an isotopy fixing the ends have isotopic
images under the inclusion of a piece. -/
theorem IsInteriorPiece.isotopicWithCompactSupport_image {X : BordismB M' N'}
    {f : S.carrier → X.carrier} (hf : IsInteriorPiece S X f) {K K' : Set S.carrier}
    (h : IsotopicFixingEnds S K K') :
    Surface.IsotopicWithCompactSupport (f '' K) (f '' K') := by
  obtain ⟨g, hg, hg0, hge, rfl⟩ := h
  set C : Set X.carrier := closure (range f)ᶜ
  have : CompactSpace C := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  have hmeet : ∀ y, f y ∈ C → y ∈ endsSet S := fun y hy => by
    by_contra hn
    have hy' : (𝓡∂ (m + 1)).IsInteriorPoint y := (isInteriorPoint_iff_notMem S y).2
      ⟨fun z e => hn (Or.inl ⟨z, e.symm⟩), fun z e => hn (Or.inr ⟨z, e.symm⟩)⟩
    obtain ⟨Φ, hyΦ, he⟩ := hf.isLocalDiffeomorphAt y hy'
    refine (closure_compl.subset hy) ?_
    rw [mem_interior_iff_mem_nhds]
    refine Filter.mem_of_superset (Φ.open_target.mem_nhds (he hyΦ ▸ Φ.map_source hyΦ)) ?_
    intro z hz
    exact ⟨Φ.invFun z, (he (Φ.map_target hz)).trans (Φ.right_inv hz)⟩
  obtain ⟨H, hH, hH0, hHf, -⟩ := exists_isotopy_of_pieces hf.continuous
    (g := (Subtype.val : C → X.carrier)) continuous_subtype_val hf.injective
    Subtype.val_injective
    (by
      rw [Subtype.range_coe]
      exact eq_univ_of_forall fun x => (em (x ∈ range f)).imp id fun h => subset_closure h)
    (fun s y => g s y) (fun _ z => z) hg continuous_snd (fun s => (g s).bijective)
    (fun _ => bijective_id) (DFunLike.congr_fun hg0) (fun _ => rfl)
    (fun s y z e => ⟨hge s y (hmeet y (e ▸ z.2)), rfl⟩)
  have h := Surface.IsotopicWithCompactSupport.of_family H hH hH0 isCompact_univ
    (fun _ x hx => absurd (mem_univ x) hx) (f '' K)
  refine (congrArg (Surface.IsotopicWithCompactSupport (f '' K)) ?_).mp h
  rw [image_image, image_image]
  exact image_congr fun y _ => hHf 1 y

end BordismPresentation.Generation

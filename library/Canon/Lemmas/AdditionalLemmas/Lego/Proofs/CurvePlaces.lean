/-
Essential curves of a copy of the interior of a surface.
-/
import Canon.Bridge.Proofs.Surface.CurveGraph.DisjointMembers
import Canon.Lemmas.BordismPresentation.Markings.CurveComplex.Proofs.Glue
import Canon.Lemmas.BordismPresentation.Markings.Nerve.Main
import Canon.Lemmas.BordismPresentation.Markings.PieceType.Essential
import Canon.Lemmas.BordismPresentation.Markings.SmallSurfaces
import Canon.Lemmas.BordismPresentation.Markings.Transport

/-!
# Curves of a copy of the interior

The curves of markings of a surface are essential in its interior.  Here they are read in a space
`T` which is homeomorphic to the interior, for example in a surface without finitely many points.

## Main definitions

* `AdditionalLemmas.Lego.place e C`: the subset of the surface given by a subset of `T`.

## Main results

* `AdditionalLemmas.Lego.exists_place`: the curves of a marking are given by essential curves.
* `AdditionalLemmas.Lego.near_of_toClass_eq`: the curves of isotopic markings have near classes.
-/

open scoped Manifold ContDiff
open Set Surface Topology BordismPresentation BordismPresentation.Markings
open BordismPresentation.CurveComplex BordismPresentation.FlagWalks

noncomputable section

namespace AdditionalLemmas.Lego

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {T : Type*} [TopologicalSpace T] {e : T ≃ₜ ↥(I.interior S)}

/-- The subset of the surface given by a subset of a copy of its interior. -/
def place (e : T ≃ₜ ↥(I.interior S)) (C : Set T) : Set S :=
  (fun x => (e x : S)) '' C

/-- Essential curves give curves which are essential in the interior. -/
theorem isInnerCurve_place {C : Set T} (h : IsEssentialCurve C) :
    IsInnerCurve (I.interior S) (place e C) := by
  have := isInnerCurve_image_val (h.image e)
  rwa [image_image] at this

/-- Disjoint curves are given by disjoint curves. -/
theorem disjoint_place {C D : Set T} : Disjoint (place e C) (place e D) ↔ Disjoint C D :=
  disjoint_image_iff (Subtype.val_injective.comp e.injective)

/-- Different subsets are given by different ones. -/
theorem place_injective : Function.Injective (place e) :=
  (Subtype.val_injective.comp e.injective).image_injective

/-- An isotopy which fixes the boundary carries the place of a curve to that of an isotopic one. -/
theorem isotopicB_of_isotopic {h : S ≃ₜ S}
    (hh : Homeomorph.IsotopicThrough (Homeomorph.fixing (I.boundary S)) h 1) {C D : Set T}
    (hCD : h '' place e C = place e D) : IsotopicB C D := by
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 hh.symm
  choose k hk hkF using hF
  have hI : ∀ t x, x ∈ I.interior S → F (t, x) ∈ I.interior S := fun t x hx => by
    rw [← I.compl_boundary] at hx ⊢
    intro h
    rw [← hkF t x] at h
    exact hx ((k t).injective (hk t _ h) ▸ h)
  let Φ : unitInterval → T → T := fun t x => e.symm ⟨F (t, e x), hI t _ (e x).2⟩
  have hΦ : ∀ t x, (e (Φ t x) : S) = F (t, e x) := fun t x => by
    simp only [Φ, Homeomorph.apply_symm_apply]
  have hinj : Function.Injective fun x : T => (e x : S) := Subtype.val_injective.comp e.injective
  have hc : Continuous fun p : unitInterval × C => Φ p.1 p.2 :=
    e.symm.continuous.comp (Continuous.subtype_mk (F.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp (e.continuous.comp
        (continuous_subtype_val.comp continuous_snd))))) _)
  refine ⟨fun p => Φ p.1 p.2, hc, fun t => ?_, fun x => hinj ((hΦ 0 x).trans (h0 _)), ?_⟩
  · refine IsEmbedding.of_comp (hc.comp (continuous_const.prodMk continuous_id))
      (continuous_subtype_val.comp e.continuous) ?_
    have : (fun x : T => (e x : S)) ∘ (fun x : C => Φ t x) = k t ∘ Subtype.val ∘ e ∘ Subtype.val :=
      funext fun x => (hΦ t x).trans (hkF t _).symm
    exact this ▸ (k t).isEmbedding.comp
      (IsEmbedding.subtypeVal.comp (e.isEmbedding.comp IsEmbedding.subtypeVal))
  · refine hinj.image_injective (Eq.trans ?_ hCD)
    rw [← range_comp, place, image_image, image_eq_range]
    exact congrArg range (funext fun x => (hΦ 1 x).trans (h1 _))

variable [IsManifold I ∞ S] {X : ESurface I S} {g n : ℕ}

/-- The curves of a marking are given by essential curves. -/
theorem exists_place (hS : IsOfType S g n 0) {M : Marking X} {c : Set S} (hc : c ∈ M.curves) :
    ∃ C : {C : Set T // IsEssentialCurve C}, place e C.1 = c := by
  have hcI := curve_subset_interior M hc
  have hC := isEssentialCurve_of_mem_inner (isAdapted_interior (isConnected_interior X hS) M)
    ⟨hc, hcI⟩
  refine ⟨(literalGraphCongr e).symm ⟨_, hC⟩, Eq.trans ?_ (image_val_preimage hcI)⟩
  show (fun x => (e x : S)) '' (e.symm '' _) = _
  simp [image_image]

variable [FiniteDimensional ℝ E]

/-- The curves of markings of one class have near classes. -/
theorem near_of_toClass_eq (hS : IsOfType S g n 0) {A B : Marking X} (h : A.toClass = B.toClass)
    {C D : {C : Set T // IsEssentialCurve C}} (hC : place e C.1 ∈ A.curves)
    (hD : place e D.1 ∈ B.curves) : Near (curveGraph T) (classOf C) (classOf D) := by
  obtain ⟨k, hk, hkA⟩ := exists_imageMarking_eq h
  rw [← hkA] at hD
  obtain ⟨c, hc, hcD⟩ := hD
  obtain ⟨C', rfl⟩ := exists_place (e := e) hS hc
  have h1 : classOf C' = classOf D :=
    (EssentialCurveClass.mk_eq_mk_iff C'.2 D.2).2 (isotopicB_of_isotopic hk hcD)
  rw [← h1]
  by_cases h : place e C.1 = place e C'.1
  · exact .inl (congrArg classOf (Subtype.ext (place_injective h)))
  · exact near_classOf (literalGraph_adj_of_disjoint
      (disjoint_place.1 (A.pairwise_disjoint hC hc h)))

end AdditionalLemmas.Lego

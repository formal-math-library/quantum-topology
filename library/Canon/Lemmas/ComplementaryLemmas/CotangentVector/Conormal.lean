import Canon.Lemmas.ComplementaryLemmas.CotangentVector.Fiber
import Canon.Lemmas.ComplementaryLemmas.CotangentVector.Immersion
import Canon.Lemmas.ComplementaryLemmas.CotangentVector.Unramified
import Canon.Lemmas.ComplementaryLemmas.CotangentVector.ZeroSection
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-!
# Closures of conormal bundles

A locally closed subscheme of an integral scheme is open or misses a nonempty open subset. So the
closure of its conormal bundle is generically contained in the zero section.

## Main results

* `ComplementaryLemmas.CotangentVector.exists_open_closure_conormal`: the closure of the conormal bundle of
  a locally closed subscheme is zero over a nonempty open subset.
* `ComplementaryLemmas.CotangentVector.conormal_rationalPoint`: all cotangent vectors at a rational point
  are conormal to it.
-/

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory

noncomputable section

namespace ComplementaryLemmas

variable {k : Type u} [Field k] {X Z : Over (Spec (.of k))}

/-- An immersion with dense image into an integral scheme is an open immersion. -/
theorem isOpenImmersion_of_denseRange {X Z : Scheme.{u}} [IsIntegral X] (i : Z ⟶ X) [IsImmersion i]
    (h : DenseRange i) : IsOpenImmersion i := by
  have : Surjective i.liftCoborder := by
    refine ⟨fun x => ?_⟩
    have hx : i.coborderRange.ι x ∈ Set.range i := by
      have := x.2
      change _ ∈ coborder (Set.range i) at this
      rwa [coborder, h.closure_range, ← Set.compl_eq_univ_sdiff, compl_compl] at this
    obtain ⟨z, hz⟩ := hx
    refine ⟨z, i.coborderRange.ι.isOpenEmbedding.injective ?_⟩
    rw [← hz, ← Scheme.Hom.comp_apply, i.liftCoborder_ι]
  have := isIso_of_isClosedImmersion_of_surjective i.liftCoborder
  rw [← i.liftCoborder_ι]
  infer_instance

/-- The closure of the conormal bundle of a locally closed subscheme of an integral smooth scheme is
contained in the zero section over a nonempty open subset. -/
theorem CotangentVector.exists_open_closure_conormal [IsIntegral X.left] [Smooth X.hom] (i : Z ⟶ X)
    [IsImmersion i.left] : ∃ U : X.left.Opens, (U : Set X.left).Nonempty ∧
      ∀ v ∈ closure (CotangentVectorAlong.vector (f := i) ''
        (CotangentVectorAlong.pullback ⁻¹' zeroSection Z)), v.point.image ∈ U → v.covector = 0 := by
  by_cases h : DenseRange i.left
  · have := isOpenImmersion_of_denseRange i.left h
    refine ⟨⊤, Set.univ_nonempty, fun v hv _ => ?_⟩
    refine closure_minimal ?_ isClosed_zeroSection hv
    rintro _ ⟨w, hw, rfl⟩
    exact (injective_iff_map_eq_zero _).1 (codifferential_bijective i w.point).1 _ hw
  · refine ⟨⟨(closure (Set.range i.left))ᶜ, isClosed_closure.isOpen_compl⟩, ?_, fun v hv hU => ?_⟩
    · exact Set.nonempty_compl.2 fun h' => h (dense_iff_closure_eq.2 h')
    · let := RationalPoint.zariskiTopology X
      have hc : IsClosed {v : CotangentVector X | v.point.image ∈ closure (Set.range i.left)} :=
        isClosed_closure.preimage (continuous_induced_dom.comp continuous_point)
      refine (hU (closure_minimal ?_ hc hv)).elim
      rintro _ ⟨w, -, rfl⟩
      exact subset_closure ⟨w.point.image, rfl⟩

/-- A rational point is an immersion. -/
instance RationalPoint.isImmersion (x : RationalPoint X) : IsImmersion x.left := by
  have h : IsImmersion (𝟙 (Spec (.of k))) := inferInstance
  have : IsImmersion (x.left ≫ X.hom) := by rwa [x.left_comp_hom]
  exact .of_comp x.left X.hom

/-- The conormal bundle of a rational point consists of all cotangent vectors at it. -/
theorem CotangentVector.conormal_rationalPoint (x : RationalPoint X) :
    CotangentVectorAlong.vector (f := x) '' (CotangentVectorAlong.pullback ⁻¹' zeroSection _) =
      {v : CotangentVector X | v.point = x} := by
  have : FormallyUnramified (𝟙_ (Over (Spec (.of k)))).hom :=
    inferInstanceAs (FormallyUnramified (𝟙 (Spec (.of k))))
  ext v
  constructor
  · rintro ⟨⟨p, ξ⟩, -, rfl⟩
    exact (congrArg (· ≫ x) (Subsingleton.elim p (𝟙 _))).trans (Category.id_comp x)
  · suffices h : ∀ q, 𝟙 _ ≫ x = q → ∀ ξ : CotangentSpace q,
        ∃ w : CotangentVectorAlong x, w.vector = ⟨q, ξ⟩ by
      rintro rfl
      obtain ⟨w, hw⟩ := h v.point (Category.id_comp _) v.covector
      exact ⟨w, Subsingleton.elim _ _, hw⟩
    rintro _ rfl ξ
    exact ⟨⟨𝟙 _, ξ⟩, rfl⟩

end ComplementaryLemmas

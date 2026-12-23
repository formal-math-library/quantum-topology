/-
The exchange of two decorated tori with different classes.
-/
import Canon.Lemmas.Bordism.DisjointUnion
import Canon.Lemmas.CGP.SumCylinder
import Canon.Lemmas.CGP.TorusSurface
import Canon.Surface.MappingClassGroup

/-!
# The exchange of two decorated tori with different classes

The disjoint union of the decorated torus whose class takes a non-zero value `a` on the loop
around the first circle and of the decorated torus with the zero class has a diffeomorphism
which exchanges the two tori.  No diffeomorphism in its mapping class pulls the class of the
disjoint union back to itself: such a diffeomorphism carries the first torus to the second,
where the class is zero.

## Main definitions

* `CGP.torusPair r a`: the disjoint union of the two decorated tori.
* `CGP.torusSwap r a`: the exchange of the two tori, in the group of diffeomorphisms.

## Main results

* `CGP.apply_inl_mem_range_inr_of_mk_eq_torusSwap`: a diffeomorphism in the mapping class of
  the exchange carries the first torus into the second.
* `CGP.not_isPullbackOn_of_mk_eq_torusSwap`: no diffeomorphism in the mapping class of the
  exchange pulls the class of the disjoint union back to itself.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Manifold Set

noncomputable section

namespace CGP

variable (r : ℕ) (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))

/-- The disjoint union of the decorated torus with the class of the first angle with the value
`a` and of the decorated torus with the zero class. -/
abbrev torusPair : DecoratedSurface r :=
  (torusSurface r (torusClass r a)).sum (torusSurface r 0)

/-- The disjoint union of the two decorated tori has no marked point. -/
theorem pt_image_marks_torusPair : MarkedPoint.pt '' (torusPair r a).marks = ∅ := by
  change MarkedPoint.pt '' (MarkedPoint.inl '' (∅ : Set (MarkedPoint r flatTorus)) ∪
    MarkedPoint.inr '' (∅ : Set (MarkedPoint r flatTorus))) = ∅
  rw [image_empty, image_empty, union_empty, image_empty]

/-- The exchange of the two tori of `CGP.torusPair r a`, a member of the group of the
orientation-preserving diffeomorphisms of its surface. -/
def torusSwap : Surface.diffeoGroup (torusPair r a).surface.orientation
    (MarkedPoint.pt '' (torusPair r a).marks) :=
  ⟨(ClosedOrientedManifold.sumComm flatTorus flatTorus).toHomeomorph, by
    refine ⟨⟨⟨(ClosedOrientedManifold.sumComm flatTorus flatTorus).contMDiff,
      (ClosedOrientedManifold.sumComm flatTorus flatTorus).symm.contMDiff,
      ClosedOrientedManifold.preserves_sumComm flatTorus flatTorus⟩, ?_⟩, ?_⟩
    · intro x hx
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
      exact hx.elim
    · change _ '' _ = _
      rw [pt_image_marks_torusPair, image_empty]⟩

/-- The exchange carries a point of the first torus to the same point of the second. -/
theorem torusSwap_apply_inl (x : FlatTorus 2) :
    ((torusSwap r a : Surface.diffeoGroup (torusPair r a).surface.orientation
        (MarkedPoint.pt '' (torusPair r a).marks)) :
      (torusPair r a).surface.carrier ≃ₜ (torusPair r a).surface.carrier) (Sum.inl x) =
        Sum.inr x :=
  rfl

/-- A diffeomorphism in the mapping class of the exchange carries the first torus into the
second. -/
theorem apply_inl_mem_range_inr_of_mk_eq_torusSwap
    (f : Surface.diffeoGroup (torusPair r a).surface.orientation
      (MarkedPoint.pt '' (torusPair r a).marks))
    (hf : (QuotientGroup.mk f : Surface.Mod (torusPair r a).surface.orientation
      (MarkedPoint.pt '' (torusPair r a).marks)) = QuotientGroup.mk (torusSwap r a))
    (x : FlatTorus 2) :
    (f : (torusPair r a).surface.carrier ≃ₜ (torusPair r a).surface.carrier) (Sum.inl x) ∈
      range (Sum.inr : FlatTorus 2 → (torusPair r a).surface.carrier) := by
  obtain ⟨F, -, hF, hF0, hF1⟩ := Surface.Mod.mk_eq_mk_iff.1 hf
  have hcont : Continuous fun t : ℝ => F t (Sum.inl x) :=
    hF.continuous.comp (Continuous.prodMk_left (Sum.inl x))
  have hcl : IsClopen {t : ℝ | F t (Sum.inl x) ∈
      range (Sum.inr : FlatTorus 2 → (torusPair r a).surface.carrier)} :=
    ⟨isClosed_range_inr.preimage hcont, isOpen_range_inr.preimage hcont⟩
  have h1 : (1 : ℝ) ∈ {t : ℝ | F t (Sum.inl x) ∈
      range (Sum.inr : FlatTorus 2 → (torusPair r a).surface.carrier)} := by
    rw [Set.mem_ofPred_eq, hF1]
    exact ⟨x, (torusSwap_apply_inl r a x).symm⟩
  have h0 : (0 : ℝ) ∈ {t : ℝ | F t (Sum.inl x) ∈
      range (Sum.inr : FlatTorus 2 → (torusPair r a).surface.carrier)} := by
    rw [hcl.eq_univ ⟨1, h1⟩]
    trivial
  rw [Set.mem_ofPred_eq, hF0] at h0
  exact h0

/-- No diffeomorphism in the mapping class of the exchange pulls the class of the disjoint union
back to itself, when `a` is not zero: the class takes the value `a` on the loop around the first
circle of the first torus, and the diffeomorphism carries this loop into the second torus, where
the class is zero. -/
theorem not_isPullbackOn_of_mk_eq_torusSwap (ha : a ≠ 0)
    (f : Surface.diffeoGroup (torusPair r a).surface.orientation
      (MarkedPoint.pt '' (torusPair r a).marks))
    (hf : (QuotientGroup.mk f : Surface.Mod (torusPair r a).surface.orientation
      (MarkedPoint.pt '' (torusPair r a).marks)) = QuotientGroup.mk (torusSwap r a)) :
    ¬ relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      (f : (torusPair r a).surface.carrier ≃ₜ (torusPair r a).surface.carrier)
      (torusPair r a).cohomologyClass (torusPair r a).cohomologyClass := by
  rintro ⟨ι, hι, hιf, hc⟩
  have hclass : (torusPair r a).cohomologyClass =
      DecoratedSurface.extendInl (torusSurface r (torusClass r a)) (torusSurface r 0)
        (torusClass r a) :=
    (DecoratedSurface.cohomologyClass_sum (torusSurface r (torusClass r a))
      (torusSurface r 0)).trans
      ((congrArg (DecoratedSurface.extendInl (torusSurface r (torusClass r a))
          (torusSurface r 0) (torusClass r a) + ·)
        (map_zero (DecoratedSurface.extendInr (torusSurface r (torusClass r a))
          (torusSurface r 0)))).trans (add_zero _))
  have e1 : relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      _ ((torusLoop r).map
        (DecoratedSurface.sumInl (torusSurface r (torusClass r a))
          (torusSurface r 0)).continuous)
      (torusPair r a).cohomologyClass = a := by
    rw [hclass]
    exact (relativeCohomology.evalLoop_extend _ _ _ _ (torusLoop r) (torusClass r a)).trans
      (evalLoop_torusClass r a)
  have hnot : ι (DecoratedSurface.sumInl (torusSurface r (torusClass r a)) (torusSurface r 0)
      (torusPoint r 0)) ∉ range (DecoratedSurface.sumInl (torusSurface r (torusClass r a))
        (torusSurface r 0)) := by
    rintro ⟨w, hw⟩
    obtain ⟨y, hy⟩ := apply_inl_mem_range_inr_of_mk_eq_torusSwap r a f hf (torusPoint r 0).1
    have h2 := (congrArg Subtype.val hw).trans (hιf _)
    exact Sum.inl_ne_inr (h2.trans hy.symm)
  have e2 : relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      _ (((torusLoop r).map
        (DecoratedSurface.sumInl (torusSurface r (torusClass r a))
          (torusSurface r 0)).continuous).map ι.continuous)
      (torusPair r a).cohomologyClass = 0 := by
    rw [hclass]
    exact relativeCohomology.evalLoop_extend_of_notMem _ _ _ _ hnot _ _
  have e3 := relativeCohomology.evalLoop_map (R := ℤ)
    (A := ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ι hι ((torusLoop r).map
      (DecoratedSurface.sumInl (torusSurface r (torusClass r a))
        (torusSurface r 0)).continuous) (torusPair r a).cohomologyClass
  rw [hc] at e3
  exact ha (e1.symm.trans (e3.trans e2))

end CGP

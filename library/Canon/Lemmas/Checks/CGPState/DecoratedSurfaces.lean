/-
The opposite of a decorated surface and the class of a disjoint union.
-/
import Canon.Bordism.ThreeDimExtendedTQFT
import Canon.CGP.DecoratedSurface
import Canon.Lemmas.AlgebraicTopology.RelativeValues
import Canon.Lemmas.Manifold.CompactCohomologyOneFinite
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.RelativeCohomology.Discrete
import Canon.Lemmas.RelativeCohomology.Forget

/-!
# The opposite and the disjoint union of decorated surfaces

The source gives every decorated surface an opposite: the surface has the opposite orientation,
the marked points have the opposite signs and the opposite tangent vectors, and the colours, the
cohomology class and the Lagrangian subspace stay.  This file shows that the opposite is a decorated
surface, which fixes the rule of signs on the meridians, and that the cohomology class, given
relative to the base points, is the same as a class of the complement of the marked points.  So the
class of a disjoint union is the only one that restricts to the two classes.

## Main results

* `Checks.CGPState.oppositePoint`, `Checks.CGPState.opposite`: the opposite of a marked point and
  of a decorated surface.
* `Checks.CGPState.bijective_forget`: the base points do not change the first cohomology.
* `Checks.CGPState.eq_sumClass`: the class of the disjoint union is determined by its restrictions.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CGP Set

noncomputable section

namespace Checks.CGPState

variable {r : ℕ}

/-- The opposite of a marked point: the opposite sign and the opposite tangent vector, with the
same colour. -/
def oppositePoint {S : ClosedOrientedManifold 2} (p : MarkedPoint r S) :
    MarkedPoint r S.reverse where
  pt := p.pt
  positive := !p.positive
  vec := -p.vec
  vec_ne_zero := (neg_ne_zero (a := (p.vec : EuclideanSpace ℝ (Fin 2)))).2 p.vec_ne_zero
  colour := p.colour
  degree := p.degree
  hasDegree := p.hasDegree

/-- The reflection of the plane in its first axis. -/
def flip : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Submodule.span ℝ {EuclideanSpace.single (1 : Fin 2) (1 : ℝ)})ᗮ.reflection

/-- The reflection in the first axis changes the sign of the second coordinate. -/
theorem flip_apply (a b : ℝ) : flip !₂[a, b] = !₂[a, -b] := by
  have h0 : flip (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = EuclideanSpace.single 0 1 :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_orthogonal_singleton_iff_inner_right.2
      (by rw [EuclideanSpace.inner_single_left]; simp))
  have h1 : flip (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = -EuclideanSpace.single 1 1 :=
    Submodule.reflection_orthogonalComplement_singleton_eq_neg _
  have h : (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) =
      a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp
  rw [h, map_add, map_smul, map_smul, h0, h1]
  ext i
  fin_cases i <;> simp

/-- A meridian of a point of a surface, run backwards, is a meridian of the point for the opposite
orientation of the surface. The two sets `P` and `Q` of points to be avoided are the same. -/
theorem isPositiveLoopAround_symm {S : ClosedOrientedManifold 2} {P : Set S.carrier}
    {Q : Set S.reverse.carrier} (hQ : Q = P) {x : S.carrier} {y : ↥Pᶜ} {γ : Path y y}
    (h : IsPositiveLoopAround S P x γ) (f : C(↥Pᶜ, ↥Qᶜ))
    (hf : ∀ z, (f z : S.reverse.carrier) = (z : S.carrier)) :
    IsPositiveLoopAround S.reverse Q x (γ.symm.map f.continuous) := by
  obtain ⟨e, he, hes, heo, he0, heP, heγ⟩ := h
  have hfs : ContMDiff (𝓡 2) (𝓡 2) ∞ (flip : EuclideanSpace ℝ (Fin 2) → _) :=
    flip.contDiff.contMDiff
  have h1 : (Manifold.Orientation.euclidean 2).Preserves (-S.orientation) (e ∘ flip) :=
    Manifold.Orientation.Preserves.comp (Manifold.Orientation.preserves_neg_neg_iff.2 heo)
      (Manifold.Orientation.euclidean_reverses_reflection _ (by simp))
      (hes.mdifferentiable (by simp)) (hfs.mdifferentiable (by simp))
  have h2 : (e ∘ flip) 0 = x := by rw [Function.comp_apply, map_zero, he0]
  have h3 : e ∘ flip '' Metric.closedBall 0 1 ∩ P = {x} := by
    rw [image_comp, LinearIsometryEquiv.image_closedBall, map_zero]
    exact heP
  have h4 (t : unitInterval) : (γ.symm t : S.carrier) =
      (e ∘ flip) !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)] := by
    rw [Path.symm_apply, Function.comp_apply, heγ, Function.comp_apply, flip_apply,
      unitInterval.coe_symm_eq]
    have h5 : 2 * Real.pi * (1 - (t : ℝ)) = 2 * Real.pi - 2 * Real.pi * t := by ring
    rw [h5, Real.cos_two_pi_sub, Real.sin_two_pi_sub]
  subst hQ
  exact ⟨e ∘ flip, he.comp flip.toHomeomorph.isOpenEmbedding, hes.comp hfs, h1, h2, h3,
    fun t => (hf _).trans (h4 t)⟩

section Opposite

variable (S : DecoratedSurface r)

/-- The opposite marked points lie at the same places as the marked points. -/
theorem image_pt_oppositePoint :
    MarkedPoint.pt '' (oppositePoint '' S.marks) = MarkedPoint.pt '' S.marks := by
  rw [image_image]
  rfl

/-- The identity map, from the complement of the marked points of the opposite surface to the
complement of the marked points. -/
def sameComplement : C(↥(MarkedPoint.pt '' (oppositePoint '' S.marks))ᶜ,
    ↥(MarkedPoint.pt '' S.marks)ᶜ) where
  toFun z := ⟨z.1, fun h => z.2 ((image_pt_oppositePoint S).ge h)⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- The identity map of the complements of the marked points takes the base points to the base
points. -/
theorem mapsTo_sameComplement : MapsTo (sameComplement S) (Subtype.val ⁻¹' range S.base)
    (Subtype.val ⁻¹' range S.base) :=
  fun _ h => h

/-- **The opposite of a decorated surface**: the opposite orientation, the opposite marked points,
and the same base points, cohomology class and Lagrangian subspace. -/
def opposite : DecoratedSurface r where
  toExtendedSurface := S.toExtendedSurface.reverse
  numComponentsB := S.numComponentsB
  base := S.base
  existsUnique_base := S.existsUnique_base
  marks := oppositePoint '' S.marks
  finite_marks := S.finite_marks.image _
  injOn_pt := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
    rw [S.injOn_pt hp hq h]
  base_notMem i h := S.base_notMem i ((image_pt_oppositePoint S).le h)
  cohomologyClass := relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
    (sameComplement S) (mapsTo_sameComplement S) S.cohomologyClass
  exists_loop := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨y, γ, hγ, hval⟩ := S.exists_loop p hp
    let ι : C(↥(MarkedPoint.pt '' S.marks)ᶜ, ↥(MarkedPoint.pt '' (oppositePoint '' S.marks))ᶜ) :=
      ⟨fun z => ⟨z.1, fun h => z.2 ((image_pt_oppositePoint S).le h)⟩,
        continuous_subtype_val.subtype_mk _⟩
    refine ⟨ι y, γ.symm.map ι.continuous,
      isPositiveLoopAround_symm (image_pt_oppositePoint S) hγ ι fun _ => rfl, ?_⟩
    refine (relativeCohomology.evalLoop_map (sameComplement S) (mapsTo_sameComplement S)
      (γ.symm.map ι.continuous) S.cohomologyClass).trans ?_
    refine (relativeCohomology.evalLoop_symm _ γ S.cohomologyClass).trans ?_
    rw [hval]
    change -(if p.positive then -p.degree else p.degree) =
      if !p.positive then -p.degree else p.degree
    cases p.positive <;> simp

end Opposite

/-- **Base points and first cohomology.** Let `B` be a finite set of points of a space, no two of
them joined by a path. A class of the first cohomology relative to `B` is the same as a class of
the first cohomology. -/
theorem bijective_forget_of_finite (R : Type*) [CommRing R] {X : Type*} [TopologicalSpace X]
    [T1Space X] (A : Type*) [AddCommGroup A] [Module R A] {B : Set X} (hB : B.Finite)
    (h : ∀ x ∈ B, ∀ y ∈ B, Joined x y → x = y) :
    Function.Bijective (relativeCohomology.forget R X A B 1) := by
  refine ⟨fun c c' hc => ?_, fun a => ?_⟩
  · have h1 (x : X) (γ : Path x x) : relativeCohomology.evalLoop R A B γ c =
        relativeCohomology.evalLoop R A B γ c' := by
      rw [← singularCohomologyB.evalLoop_forget, hc, singularCohomologyB.evalLoop_forget]
    refine relativeCohomology.eq_of_evalLoop_of_evalPath B c c' h1 fun x y hx hy γ => ?_
    obtain rfl := h x hx y hy ⟨γ⟩
    rw [relativeCohomology.evalPath_eq_evalLoop, relativeCohomology.evalPath_eq_evalLoop, h1]
  · have := hB.to_subtype
    have h0 : MapsTo (ContinuousMap.id X) (∅ : Set X) B := mapsTo_empty _ _
    have h1 : Subsingleton (relativeCohomology R ↥B A (Subtype.val ⁻¹' (∅ : Set X)) 1) :=
      relativeCohomology.subsingleton_of_discreteTopology R A _ one_ne_zero
    obtain ⟨a, rfl⟩ := (relativeCohomology.forget_empty_bijective R A rfl 1).2 a
    obtain ⟨c, rfl⟩ := relativeCohomology.exists_map_id_eq_of_map_restrict_eq_zero R A 1 h0
      (fun _ hx => hx) a (h1.elim _ _)
    exact ⟨c, (relativeCohomology.forget_map_id R A 1 h0 c).symm⟩

/-- **The class of a decorated surface may be given without base points**: as there is one base
point in each component of the surface, the classes relative to the base points are the classes of
the complement of the marked points. -/
theorem bijective_forget (S : DecoratedSurface r) : Function.Bijective (relativeCohomology.forget ℤ
    ↥(MarkedPoint.pt '' S.marks)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (Subtype.val ⁻¹' range S.base) 1) := by
  refine bijective_forget_of_finite ℤ _ ((finite_range S.base).preimage
    Subtype.val_injective.injOn) ?_
  rintro x ⟨i, hi⟩ y ⟨j, hj⟩ h
  obtain ⟨k, -, hk⟩ := S.existsUnique_base x.1
  have h1 : S.base i ∈ connectedComponent x.1 := by
    rw [hi]
    exact mem_connectedComponent
  have h2 : S.base j ∈ connectedComponent x.1 := by
    rw [hj]
    exact pathComponent_subset_component _ (h.map continuous_subtype_val)
  exact Subtype.ext (hi.symm.trans ((congrArg S.base ((hk i h1).trans (hk j h2).symm)).trans hj))

/-- The class of a decorated surface is known from its values on the closed curves outside the
marked points. -/
theorem eq_of_forall_evalLoop_eq (S : DecoratedSurface r)
    (c : relativeCohomology ℤ ↥(MarkedPoint.pt '' S.marks)ᶜ
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (Subtype.val ⁻¹' range S.base) 1)
    (h : ∀ (y : ↥(MarkedPoint.pt '' S.marks)ᶜ) (γ : Path y y),
      relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ c =
        relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
          S.cohomologyClass) :
    c = S.cohomologyClass := by
  refine (bijective_forget S).1 (sub_eq_zero.1 ?_)
  refine singularCohomologyB.eq_zero_of_forall_evalLoop_eq_zero ℤ _ _ _ fun x γ => ?_
  rw [map_sub, singularCohomologyB.evalLoop_forget, singularCohomologyB.evalLoop_forget, h,
    sub_self]

/-! ### The disjoint union -/

/-- A closed curve that starts in the open and closed image of an embedding is the image of a closed
curve. -/
theorem exists_map_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (hf : Topology.IsEmbedding f) (hr : IsClopen (range f)) (x : X) (γ : Path (f x) (f x)) :
    ∃ δ : Path x x, δ.map f.continuous = γ := by
  have h (t : unitInterval) : γ t ∈ range f := by
    have h1 : range γ ⊆ range f :=
      (isPreconnected_range γ.continuous).subset_isClopen hr
        ⟨f x, ⟨0, γ.source⟩, x, rfl⟩
    exact h1 ⟨t, rfl⟩
  choose g hg using h
  have hc : Continuous g := hf.continuous_iff.2 (by
    rw [show f ∘ g = γ from funext hg]
    exact γ.continuous)
  exact ⟨⟨⟨g, hc⟩, hf.injective ((hg 0).trans γ.source), hf.injective ((hg 1).trans γ.target)⟩,
    Path.ext (funext hg)⟩

variable (S S' : DecoratedSurface r)

/-- The class of a disjoint union on the closed curves of the first surface. -/
theorem evalLoop_sumClass_inl {x : ↥(MarkedPoint.pt '' S.marks)ᶜ} (δ : Path x x) :
    relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _
        (δ.map (S.sumInl S').continuous) (S.sumClass S') =
      relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ δ S.cohomologyClass := by
  rw [DecoratedSurface.sumClass, map_add, relativeCohomology.evalLoop_extend,
    relativeCohomology.evalLoop_extend_of_notMem, add_zero]
  rintro ⟨w, hw⟩
  exact Sum.inr_ne_inl (congrArg Subtype.val hw)

/-- The class of a disjoint union on the closed curves of the second surface. -/
theorem evalLoop_sumClass_inr {x : ↥(MarkedPoint.pt '' S'.marks)ᶜ} (δ : Path x x) :
    relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _
        (δ.map (S.sumInr S').continuous) (S.sumClass S') =
      relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ δ
        S'.cohomologyClass := by
  rw [DecoratedSurface.sumClass, map_add, relativeCohomology.evalLoop_extend_of_notMem,
    relativeCohomology.evalLoop_extend, zero_add]
  rintro ⟨w, hw⟩
  exact Sum.inl_ne_inr (congrArg Subtype.val hw)

/-- **The class of a disjoint union is the only one that restricts to the two classes**: a class
that takes, on the closed curves of each of the two surfaces, the values of its class is the class
of the disjoint union. -/
theorem eq_sumClass (c : relativeCohomology ℤ ↥(MarkedPoint.pt '' S.sumMarks S')ᶜ
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (Subtype.val ⁻¹' range (S.sumBase S')) 1)
    (h : ∀ (y) (γ : Path y y), relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _
        (γ.map (S.sumInl S').continuous) c =
      relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ S.cohomologyClass)
    (h' : ∀ (y) (γ : Path y y), relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _
        (γ.map (S.sumInr S').continuous) c =
      relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ S'.cohomologyClass) :
    c = S.sumClass S' := by
  refine eq_of_forall_evalLoop_eq (S.sum S') c fun y γ => ?_
  have hy : y ∈ range (S.sumInl S') ∨ y ∈ range (S.sumInr S') := by
    rw [S.range_sumInl S', S.range_sumInr S']
    obtain ⟨a | b, -⟩ := y
    exacts [.inl ⟨a, rfl⟩, .inr ⟨b, rfl⟩]
  obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := hy
  · obtain ⟨δ, rfl⟩ := exists_map_eq (S.sumInl S') (S.isEmbedding_sumInl S')
      (S.isClopen_range_sumInl S') x γ
    exact (h x δ).trans (evalLoop_sumClass_inl S S' δ).symm
  · obtain ⟨δ, rfl⟩ := exists_map_eq (S.sumInr S') (S.isEmbedding_sumInr S')
      (S.isClopen_range_sumInr S') x γ
    exact (h' x δ).trans (evalLoop_sumClass_inr S S' δ).symm

end Checks.CGPState

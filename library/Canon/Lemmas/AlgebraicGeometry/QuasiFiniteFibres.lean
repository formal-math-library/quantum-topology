import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Quasi-finite morphisms from their fibres over closed points

A morphism locally of finite type of Jacobson schemes is locally quasi-finite as soon as its fibres
over the images of closed points have finitely many closed points.  Over an algebraically closed
field these are the rational points.

## Main results

* `AlgebraicGeometry.LocallyQuasiFinite.of_finite_closedPoints_fibre`
* `AlgebraicGeometry.locallyQuasiFinite_iff_finite_rationalPoints`
-/

universe u

open CategoryTheory TopologicalSpace

noncomputable section

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- A morphism that takes closed points to closed points and has finitely many closed points in each
fibre over the image of one is locally quasi-finite. -/
theorem LocallyQuasiFinite.of_finite_closedPoints_fibre [JacobsonSpace X] (f : X ⟶ Y)
    [LocallyOfFiniteType f] (hc : ∀ x : X, IsClosed {x} → IsClosed {f x})
    (hf : ∀ x : X, IsClosed {x} → (f ⁻¹' {f x} ∩ closedPoints X).Finite) :
    LocallyQuasiFinite f := by
  rw [← f.quasiFiniteLocus_eq_top_iff]
  by_contra hne
  obtain ⟨x, hxW, hx⟩ := nonempty_inter_closedPoints (X := X)
    (Z := (f.quasiFiniteLocus : Set X)ᶜ)
    (Set.nonempty_compl.2 fun h ↦ hne (SetLike.coe_injective h))
    f.quasiFiniteLocus.isOpen.isClosed_compl.isLocallyClosed
  refine hxW ?_
  have hF : IsClosed (f ⁻¹' {f x}) := (hc x hx).preimage f.continuous
  have hcl := closure_inter_closedPoints hF
  have hfin := hf x hx
  have hclosed : IsClosed (f ⁻¹' {f x} ∩ closedPoints X) := by
    rw [← Set.biUnion_of_singleton (f ⁻¹' {f x} ∩ closedPoints X)]
    exact hfin.isClosed_biUnion fun z hz ↦ hz.2
  rw [hclosed.closure_eq] at hcl
  have : Finite ↥(f ⁻¹' {f x}) := by rw [← hcl]; exact hfin.to_subtype
  have : T1Space ↥(f ⁻¹' {f x}) := ⟨fun z ↦ by
    have hz : IsClosed ({z.1} : Set X) := (hcl.ge z.2).2
    have := hz.preimage continuous_subtype_val (X := ↥(f ⁻¹' {f x}))
    rwa [show Subtype.val ⁻¹' {z.1} = ({z} : Set ↥(f ⁻¹' {f x})) by ext; simp [Subtype.ext_iff]]
      at this⟩
  rw [SetLike.mem_coe, f.mem_quasiFiniteLocus, f.quasiFiniteAt_iff_isOpen_singleton_asFiber,
    ← (f.fiberHomeo (f x)).isOpen_image]
  exact isOpen_discrete _

/-- **Quasi-finite morphisms over an algebraically closed field.**  A quasi-compact morphism of
schemes locally of finite type is locally quasi-finite exactly when finitely many rational points go
to each rational point. -/
theorem locallyQuasiFinite_iff_finite_rationalPoints {K : Type u} [Field K] [IsAlgClosed K]
    {X Y : Over (Spec (.of K))} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom] (f : X ⟶ Y)
    [QuasiCompact f.left] : LocallyQuasiFinite f.left ↔ ∀ y : Over.mk (𝟙 (Spec (.of K))) ⟶ Y,
      Finite {x : Over.mk (𝟙 (Spec (.of K))) ⟶ X // x ≫ f = y} := by
  let p : Spec (.of K) := IsLocalRing.closedPoint K
  refine ⟨fun _ y => ?_, fun h => ?_⟩
  · have := (f.left.finite_preimage_singleton (y.left p)).to_subtype
    refine Finite.of_injective (β := ↥(f.left ⁻¹' {y.left p}))
      (fun x => ⟨x.1.left p, congrArg (fun y : Over.mk (𝟙 (Spec (.of K))) ⟶ Y => y.left p) x.2⟩)
      fun x x' hx => Subtype.ext (Over.OverMorphism.ext ?_)
    exact ext_of_apply_closedPoint_eq X.hom (Over.w x.1) (Over.w x'.1) (congrArg Subtype.val hx)
  · have : LocallyOfFiniteType (f.left ≫ Y.hom) := by rwa [Over.w f]
    have : LocallyOfFiniteType f.left := locallyOfFiniteType_of_comp f.left Y.hom
    have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
    have : JacobsonSpace Y.left := LocallyOfFiniteType.jacobsonSpace Y.hom
    refine .of_finite_closedPoints_fibre f.left
      (fun x hx => f.left.closePoints_subset_preimage_closedPoints hx) fun x hx => ?_
    -- the rational point of a closed point
    let r (z : X.left) (hz : IsClosed {z}) : Over.mk (𝟙 (Spec (.of K))) ⟶ X :=
      Over.homMk (pointOfClosedPoint X.hom z hz) (pointOfClosedPoint_comp X.hom z hz)
    have := h (r x hx ≫ f)
    refine (Set.finite_range fun z : {z // z ≫ f = r x hx ≫ f} => z.1.left p).subset ?_
    rintro z ⟨hz, hz'⟩
    refine ⟨⟨r z hz', Over.OverMorphism.ext ?_⟩, pointOfClosedPoint_apply X.hom z hz' p⟩
    refine ext_of_apply_closedPoint_eq Y.hom (Over.w _) (Over.w _) ?_
    change f.left ((r z hz').left p) = f.left ((r x hx).left p)
    exact (congrArg f.left (pointOfClosedPoint_apply X.hom z hz' p)).trans
      (Eq.trans hz (congrArg f.left (pointOfClosedPoint_apply X.hom x hx p)).symm)

end AlgebraicGeometry

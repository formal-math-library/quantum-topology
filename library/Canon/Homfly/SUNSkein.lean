/-
Blanchet's category `H^{N,K}`: the purified idempotent completion of his skein category.
-/
import Canon.Homfly.CouponSkein
import Canon.Lemmas.CategoryTheory.KaroubiRibbon
import Canon.Lemmas.Homfly.SUNSkein.TangleInclusion
import Canon.Lemmas.Homfly.YoungLabels
import Canon.Lemmas.TensorCat.NegligibleQuotient
import Canon.Lemmas.TensorCat.TwistPivotalTrace
import Canon.TensorCat.IdempotentCompletion
import Canon.TensorCat.RestrictTwist
import Canon.TensorCat.Scalar
import Canon.TensorCat.TwistPivotal

/-!
# Blanchet's category `H^{N,K}`

* `Homfly.SUNSkeinCategory k N x s`: the skein category with coupons completed by the Young
  idempotents of `C_{N,K}` and divided by its negligible morphisms; with braiding, duals and twist.
* `Homfly.SUNSkeinCategory.young x s μ`: the object of a Young diagram, cut out by its Young
  idempotent.
* `YoungDiagram.sunDual N μ`: the diagram `μ†`.
-/

open CategoryTheory MonoidalCategory

universe w

noncomputable section

namespace YoungDiagram

/-- The diagram `μ†`: the skew diagram left when `μ` is removed from the rectangle with `N` rows
of length `μ₁`, rotated by a half turn.

Convention: for a `μ` with more than `N` rows, outside the source's domain, the same formula is taken.

See more: andersen-ueno-rt-from-cft p.12 -/
def sunDual (N : ℕ) (μ : YoungDiagram) : YoungDiagram where
  cells := (Finset.range N ×ˢ Finset.range (μ.rowLen 0)).filter fun c =>
    (N - 1 - c.1, μ.rowLen 0 - 1 - c.2) ∉ μ
  isLowerSet a b h ha := by
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at ha ⊢
    have h1 := h.1; have h2 := h.2
    exact ⟨⟨by omega, by omega⟩, fun hb => ha.2 (μ.up_left_mem (by omega) (by omega) hb)⟩

end YoungDiagram

namespace Homfly

variable (k : Type w) [Field k] (N : ℕ) (x s : kˣ)

/-- The idempotent completion of the skein category with coupons. -/
abbrev completedCouponSkein : LinearMonoidalCat.{w, w, w} k :=
  TensorCat.idempotentCompletion (CouponSkeinCategory k N x s)

/-- The twist of the completion is balanced with the braiding. -/
theorem isTwist_karoubiTwist :
    TensorCat.IsTwist (TensorCat.karoubiTwist (CouponSkeinCategory.twist (k := k) (N := N) x s)) :=
  Idempotents.Karoubi.isTwist_natIsoId (CouponSkeinCategory.isTwist_twist x s)

/-- The completion is spherical for the pivotal structure of the twist, since its twist is a
ribbon structure. -/
theorem isSpherical_completedCouponSkein :
    letI := TensorCat.twistPivotal _ (isTwist_karoubiTwist k N x s)
    IsSpherical (completedCouponSkein k N x s) :=
  have h : TensorCat.IsRibbon (C := completedCouponSkein k N x s)
      (TensorCat.karoubiTwist (CouponSkeinCategory.twist x s)) :=
    Idempotents.Karoubi.isRibbon_natIsoId (CouponSkeinCategory.isRibbon_twist x s)
  TensorCat.isSpherical_twistPivotal h

/-- The negligible morphisms of the completion: those whose composites with every morphism in the
opposite direction have quantum trace zero, for the pivotal structure of the twist.  They form a
tensor ideal because the completion is spherical. -/
def sunNegligibleIdeal : TensorIdeal k (completedCouponSkein k N x s) :=
  letI := TensorCat.twistPivotal _ (isTwist_karoubiTwist k N x s)
  haveI := isSpherical_completedCouponSkein k N x s
  have hm {P Q : completedCouponSkein k N x s} (f : P ⟶ Q) :=
    TensorIdeal.mem_negligible_iff_forall_leftTrace_comp_eq_zero (k := k) f
  { hom := fun P Q =>
      { carrier := {f | ∀ g : Q ⟶ P, PivotalCategoryB.leftTrace (f ≫ g) = 0}
        add_mem' := fun ha hb => (hm _).1 (add_mem ((hm _).2 ha) ((hm _).2 hb))
        zero_mem' := (hm _).1 (zero_mem _)
        smul_mem' := fun c _ ha => (hm _).1 (Submodule.smul_mem _ c ((hm _).2 ha)) }
    comp_mem := fun hα β γ =>
      ⟨(hm _).1 (((TensorIdeal.negligible k _).comp_mem ((hm _).2 hα) β γ).1),
        (hm _).1 (((TensorIdeal.negligible k _).comp_mem ((hm _).2 hα) β γ).2)⟩
    tensor_mem := fun hα β =>
      ⟨(hm _).1 (((TensorIdeal.negligible k _).tensor_mem ((hm _).2 hα) β).1),
        (hm _).1 (((TensorIdeal.negligible k _).tensor_mem ((hm _).2 hα) β).2)⟩ }

/-- The completion by all idempotents with the negligible morphisms divided out: the morphisms
of `H^{N,K}` are read in it. -/
def purifiedCouponSkein : LinearMonoidalCat.{w, w, w} k :=
  (sunNegligibleIdeal k N x s).Quotient

/-- The braiding of the purified completion. -/
instance braidedPurifiedCouponSkein : BraidedCategory (purifiedCouponSkein k N x s) :=
  inferInstanceAs (BraidedCategory (sunNegligibleIdeal k N x s).Quotient)

/-- The duals of the purified completion. -/
instance rightRigidPurifiedCouponSkein : RightRigidCategory (purifiedCouponSkein k N x s) :=
  (sunNegligibleIdeal k N x s).quotientRightRigid

/-- The point labelled by a diagram `μ` of `C_{N,K}`: the row of one upward point for each cell
of `μ`, cut down by the Young idempotent `y_μ`. -/
def labelledPoint (μ : completionLabels s) : purifiedCouponSkein k N x s :=
  let X : CouponSkeinCategory k N x s := CouponSkeinCategory.obj x s [false]
  (sunNegligibleIdeal k N x s).quotientFunctor.obj
    (TensorCat.idempotentCompletion.mk (BraidRep.tensorPow X μ.1.cells.card)
      (youngMorphism x s X μ.1)
      (youngMorphism_comp_self_of_mem x s X (CouponSkeinCategory.map_crossing x s) μ.2))

/-- The labelled point sets, up to isomorphism: rows of points, each with a sign and a label. -/
def isLabelled : ObjectProperty (purifiedCouponSkein k N x s) :=
  signedRows (labelledPoint k N x s)

instance isMonoidal_isLabelled : (isLabelled k N x s).IsMonoidal :=
  isMonoidal_signedRows _

/-- Blanchet's category `H^{N,K}` over the field `k`, written with a bar by him and taken for his
`a = x`: an object is a row of points, each with a sign and a label, a Young diagram `μ` of
`C_{N,K}`; a morphism is a combination of tangles with `N`-valent coupons between the expanded
rows, cut down by the Young idempotents of the labels, modulo the negligible ones, those `f` for
which the quantum trace of `f ≫ g` is zero for every `g` in the opposite direction.  It is realised
as the full subcategory on the labelled rows of the purified completion by all idempotents, so with
the same morphisms.

Convention: labels are Blanchet's `C_{N,K}`, read as `qInt s j ≠ 0` for `0 < j < μ₁ + μ₁^∨` (so `μ₁ + μ₁^∨ ≤ N + K`; `K` is read off `s`; x, s are free units); Andersen–Ueno keep only `Γ_{N,K}`, whose points dominate at their parameters; objects are taken up to isomorphism. The sources differ on the labels.

See more: andersen-ueno-rt-from-cft p.11
See more: blanchet-hecke-algebras-modular p.12
See more: blanchet-hecke-algebras-modular p.10 -/
def SUNSkeinCategory : LinearMonoidalCat.{w, w, w} k where
  carrier := (isLabelled k N x s).FullSubcategory

namespace SUNSkeinCategory

variable {k N}

/-- The braiding of `H^{N,K}`: the class of the braiding of tangles cut down by idempotents.

Convention: the source's structure on the completed category, carried to its quotient by the negligible morphisms, the category of section 3.6.

See more: andersen-ueno-rt-from-cft p.11 ; blanchet-hecke-algebras-modular p.10 -/
instance braidedCategory : BraidedCategory (SUNSkeinCategory k N x s) :=
  inferInstanceAs (BraidedCategory (isLabelled k N x s).FullSubcategory)

/-- The duals of `H^{N,K}`, inherited from the tangles.

Convention: the source's structure on the completed category, carried to its quotient by the negligible morphisms, the category of section 3.6.

See more: andersen-ueno-rt-from-cft p.11 ; blanchet-hecke-algebras-modular p.9 -/
instance rightRigidCategory : RightRigidCategory (SUNSkeinCategory k N x s) :=
  (isLabelled k N x s).rightRigidFullSubcategory fun _ => signedRows_rightDual _

/-- The twist of `H^{N,K}`: the class of the twist of tangles cut down by idempotents.

Convention: the source's structure on the completed category, carried to its quotient by the negligible morphisms, the category of section 3.6.

See more: andersen-ueno-rt-from-cft p.11 ; blanchet-hecke-algebras-modular p.10 -/
def twist : 𝟭 (SUNSkeinCategory k N x s) ≅ 𝟭 (SUNSkeinCategory k N x s) :=
  TensorCat.restrictTwist (isLabelled k N x s)
    (TensorIdeal.Quotient.natIsoId (sunNegligibleIdeal k N x s)
      (TensorCat.karoubiTwist (CouponSkeinCategory.twist x s)))

open Classical in
/-- The object `μ` of `H^{N,K}` for a Young diagram `μ` of `C_{N,K}`: one upward point with the
label `μ`.  It is the image of the Young idempotent `y_μ` of its expansion `□_μ`, the row of one
upward point for each cell of `μ`.  In the completed category, before the negligible morphisms are
divided out, the morphisms from `μ` to `ν` are the `y_μ f y_ν`, where `f` runs over the morphisms
from `□_μ` to `□_ν`.

Convention: the object `λ` of the completed category, one point labelled `λ`, not its expansion in `H`, carried to its quotient by the negligible morphisms, which has the same objects (and coupons); for `μ` outside `C_{N,K}`, where there is none, it is the unit object; `Γ_{N,K}` and the column `1^N` lie in `C_{N,K}`.

See more: blanchet-hecke-algebras-modular p.9 -/
def young (μ : YoungDiagram) : SUNSkeinCategory k N x s :=
  if h : μ ∈ completionLabels s then
    (⟨signedPoint (labelledPoint k N x s) (⟨μ, h⟩, false), signedRows_self _ _⟩ :
      (isLabelled k N x s).FullSubcategory)
  else 𝟙_ (SUNSkeinCategory k N x s)

/-- The invariant `S_{μν}` of the Hopf link of linking number `+1` coloured by `μ` and `ν`: the
quantum trace of the double braiding of the objects of the two diagrams, read as a scalar.

Convention: where this endomorphism of the unit object is not exactly one scalar multiple of the identity, which does not happen in the sources' cases, the value is `0`.

See more: andersen-ueno-rt-from-cft p.12
See more: blanchet-hecke-algebras-modular p.15 -/
def hopfInvariant (μ ν : YoungDiagram) : k :=
  TensorCat.endScalar k (TensorCat.sPairing (twist (k := k) (N := N) x s) (young x s μ) (young x s ν))

end SUNSkeinCategory

end Homfly

end

import Canon.ClassicalLanglands.BunDeterminant.TwistedBundle
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.FromCurve

/-!
# The comparison maps of modules from the curve

The comparison map of a twisted bundle is made of that of the associated bundle and the
identification of inverse images along a composite.

## Main results

* `ClassicalLanglands.Bun.twistedBundleComparison_eq`,
  `ClassicalLanglands.Bun.twistedBundleComparison_eq_fromCurve`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ClassicalLanglands.Bun

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C : Over (Spec (CommRingCat.of k))}
  {a b : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}

/-- The comparison map of a twisted bundle through the comparison maps of its two factors. -/
theorem twistedBundleComparison_eq (V : FDComod.{u, u} k H) (L : C.left.Modules) (φ : a ⟶ b) :
    twistedBundleComparison V L φ =
      Scheme.Modules.tensorPullback (totalMap C.hom φ.base) _ _ ≫
        Scheme.Modules.tensorMap (associatedBundleMap V φ)
          (Scheme.Modules.pullbackCompCongrIso (totalMap_fst φ.base) L).hom := by
  rewrite [twistedBundleComparison, Scheme.Modules.pullbackCompCongrIso_hom]
  refine congrArg (_ ≫ ·) (congrArg (Scheme.Modules.tensorMap _)
    (eq_of_heq (heq_comp ?_ ?_ ?_ ?_ ?hb)))
  case hb => exact NatTrans.heq_app (by exact rfl) (by exact rfl) (by exact HEq.rfl) L
  all_goals first | exact HEq.rfl | exact rfl

/-- The same with the module from the curve under its name `fromCurve`: the kernel compares the two
forms of the composite slowly. -/
theorem twistedBundleComparison_eq_fromCurve (V : FDComod.{u, u} k H) (L : C.left.Modules)
    (φ : a ⟶ b) :
    twistedBundleComparison V L φ =
      Scheme.Modules.tensorPullback (totalMap C.hom φ.base) (b.torsor.associatedBundle V)
          (fromCurve C.hom b.base L) ≫
        Scheme.Modules.tensorMap (associatedBundleMap V φ)
          (Scheme.Modules.pullbackCompCongrIso (totalMap_fst φ.base) L).hom := by
  rewrite [twistedBundleComparison, Scheme.Modules.pullbackCompCongrIso_hom]
  refine congrArg (_ ≫ ·) (congrArg (Scheme.Modules.tensorMap _)
    (eq_of_heq (heq_comp ?_ ?_ ?_ ?_ ?hb)))
  case hb => exact NatTrans.heq_app (by exact rfl) (by exact rfl) (by exact HEq.rfl) L
  all_goals first | exact HEq.rfl | exact rfl

/-- The same for families and a map given by their parts. -/
theorem heq_twistedBundleComparison {V : FDComod.{u, u} k H} (L : C.left.Modules) {φ : a ⟶ b}
    {S S' : Over (Spec (CommRingCat.of k))} {f : S' ⟶ S} (ha : a.base = S') (hb : b.base = S)
    (hf : HEq φ.base f) {M : (DetCohomology.Total C.hom S).Modules}
    (hM : HEq (b.torsor.associatedBundle V) M) {M' : (DetCohomology.Total C.hom S').Modules}
    (hM' : HEq (a.torsor.associatedBundle V) M')
    {l : (Scheme.Modules.pullback (totalMap C.hom f)).obj M ⟶ M'}
    (hl : HEq (associatedBundleMap V φ) l) :
    HEq (twistedBundleComparison V L φ)
      (Scheme.Modules.tensorPullback (totalMap C.hom f) M (fromCurve C.hom S L) ≫
        Scheme.Modules.tensorMap (N' := fromCurve C.hom S' L) l
          (Scheme.Modules.pullbackCompCongrIso (totalMap_fst f) L).hom) := by
  subst ha hb
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hM
  obtain rfl := eq_of_heq hM'
  obtain rfl := eq_of_heq hl
  exact heq_of_eq (twistedBundleComparison_eq_fromCurve V L φ)

end ClassicalLanglands.Bun

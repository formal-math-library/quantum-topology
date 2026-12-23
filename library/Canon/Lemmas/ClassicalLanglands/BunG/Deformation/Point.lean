/-
The point of a torsor as the spectrum of the base field.
-/
import Canon.ClassicalLanglands.BunDeformation
import Canon.Lemmas.ClassicalLanglands.BunG.Deformation.Maps
import Canon.Lemmas.ClassicalLanglands.BunG.Descent.Fibred

/-!
# The point of a torsor

The point of the stack of bundles given by a torsor on `X` lies over `Spec k` written as the
identity of the base; it is isomorphic to an object over `Spec k` written as the spectrum of an
algebra, which families on two charts realise.

## Main results

* `ClassicalLanglands.Bun.nonempty_ofAlgebra_iso_ofTorsor`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

namespace ClassicalLanglands.Bun

variable {k : Type u} [Field k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- The point of a torsor is isomorphic to its inverse image over the spectrum of the algebra
`k`. -/
theorem nonempty_ofAlgebra_iso_ofTorsor (E : SchemeTorsor G X) :
    Nonempty (Bun.ofAlgebra (E.pullback (fst X ((Spec (.of k)).asOver (Spec (.of k))))) ≅
      ofTorsor E) := by
  let S := (Spec (.of k)).asOver (Spec (.of k))
  let ν : S ⟶ pointBase k := Over.homMk S.hom (Category.comp_id _)
  have : IsIso ν.left := by
    show IsIso (Spec.map (CommRingCat.ofHom (algebraMap k k)))
    rw [show CommRingCat.ofHom (algebraMap k k) = 𝟙 _ from rfl, Spec.map_id]
    infer_instance
  have : IsIso ((Over.forget (Spec (CommRingCat.of k))).map ν) := ‹IsIso ν.left›
  have : IsIso ν := isIso_of_reflects_iso ν (Over.forget _)
  let f : Bun.ofAlgebra (E.pullback (fst X S)) ⟶ ofTorsor E :=
    { base := ν
      map := (SchemeTorsor.MapOver.ofPullback E (fst X (pointBase k))).lift
        (SchemeTorsor.MapOver.ofPullback E (fst X S)) (X ◁ ν) (whiskerLeft_fst X ν) }
  have : IsIso f :=
    @Functor.IsStronglyCartesian.isIso_of_base_isIso _ _ _ _ toBase _ _ _ _ (toBase.map f) f
      _ (inferInstanceAs (IsIso ν))
  exact ⟨asIso f⟩

end ClassicalLanglands.Bun

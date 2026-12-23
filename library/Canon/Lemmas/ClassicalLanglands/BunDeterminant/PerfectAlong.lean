import Canon.ClassicalLanglands.BunDeterminant.BaseChange
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundleFrame
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.MapComposite
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.PullbackComp

/-!
# Composites of base change isomorphisms of determinants

The inverse images of a family of vector bundles on a curve are families of vector bundles. Base
change isomorphisms of determinants, followed by identifications of the inverse images, compose.

## Main results

* `AlgebraicGeometry.DetCohomology.IsBundleFamily.pullback`.
* `AlgebraicGeometry.isPullbackComp_detBaseChange`.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S S' S'' : Over (Spec (.of k))}

namespace DetCohomology

open _root_.DetCohomology

variable {E : (Total f S).Modules}

/-- The inverse image of a family of vector bundles along a map of bases is a family. -/
theorem IsBundleFamily.pullback (h : IsBundleFamily E) (φ : S' ⟶ S) :
    IsBundleFamily ((Scheme.Modules.pullback (totalMap f φ)).obj E) := by
  obtain ⟨h, hf⟩ | h := h
  · exact .inl ⟨h.pullback _, hf⟩
  · exact .inr (Functor.map_isZero _ h)

end DetCohomology

open _root_.AlgebraicGeometry.DetCohomology

/-- Isomorphisms of modules act on determinants of cohomology by isomorphisms. -/
instance isIso_detCohomologyHom {E E' : (Total f S).Modules} (u : E ⟶ E') [IsIso u] :
    IsIso (detCohomologyHom u) := by
  rw [detCohomologyHom_of_isIso]
  exact ⟨detCohomologyMap (asIso u).symm, by
    rw [← detCohomologyMap_comp, Iso.self_symm_id, detCohomologyMap_refl], by
    rw [← detCohomologyMap_comp, Iso.symm_self_id, detCohomologyMap_refl]⟩

/-- Base change isomorphisms of determinants, followed by identifications of the inverse images of
modules, compose if the identifications do. -/
theorem isPullbackComp_detBaseChange {φ : S'' ⟶ S'} {ψ : S' ⟶ S} {χ : S'' ⟶ S} (e : φ ≫ ψ = χ)
    {E : (Total f S).Modules} {E' : (Total f S').Modules} {E'' : (Total f S'').Modules}
    (hE : IsBundleFamily E) (hE' : IsBundleFamily E')
    {u : (Scheme.Modules.pullback (totalMap f ψ)).obj E ⟶ E'}
    {v : (Scheme.Modules.pullback (totalMap f φ)).obj E' ⟶ E''}
    {w : (Scheme.Modules.pullback (totalMap f χ)).obj E ⟶ E''} [IsIso u] [IsIso v] [IsIso w]
    {et : totalMap f φ ≫ totalMap f ψ = totalMap f χ}
    (h : Scheme.Modules.IsPullbackComp (totalMap f φ) (totalMap f ψ) et u v w)
    {el : φ.left ≫ ψ.left = χ.left} :
    Scheme.Modules.IsPullbackComp φ.left ψ.left el (detBaseChange ψ hE ≫ detCohomologyHom u)
      (detBaseChange φ hE' ≫ detCohomologyHom v) (detBaseChange χ hE ≫ detCohomologyHom w) := by
  subst e
  have hψ := hE.pullback ψ
  have natural := isDetBaseChange_natural φ (asIso u) hψ.exists_resolution
    (hψ.isQuasiIso_pullback φ) hE'.exists_resolution (hE'.isQuasiIso_pullback φ)
    (isDetBaseChange_detBaseChange hψ) (isDetBaseChange_detBaseChange hE')
  have comp := isDetBaseChange_comp φ ψ hE.exists_resolution (hE.isQuasiIso_pullback ψ)
    (hE.isQuasiIso_pullback (φ ≫ ψ)) (isDetBaseChange_detBaseChange hE)
    (isDetBaseChange_detBaseChange hψ) (isDetBaseChange_detBaseChange hE)
  have e : (Scheme.Modules.pullback (totalMap f φ)).mapIso (asIso u) ≪≫ asIso v =
      Scheme.Modules.pullbackCompCongrIso et E ≪≫ asIso w := Iso.ext h
  have e' := congrArg detCohomologyMap e
  have ei : Scheme.Modules.pullbackCompCongrIso et E = pullbackTotalIso E φ ψ := rfl
  rw [detCohomologyMap_comp, detCohomologyMap_comp, ei] at e'
  refine Scheme.Modules.isPullbackComp_rfl ?_
  rw [detCohomologyHom_of_isIso, detCohomologyHom_of_isIso, detCohomologyHom_of_isIso,
    ← Category.assoc (_ : _ ⟶ _) (detBaseChange (φ ≫ ψ) hE), comp, Functor.map_comp]
  simp only [Category.assoc]
  rw [← e', reassoc_of% natural]

end AlgebraicGeometry

end

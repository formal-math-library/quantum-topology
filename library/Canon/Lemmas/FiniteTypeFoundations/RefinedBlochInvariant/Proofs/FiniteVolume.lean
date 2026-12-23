/-
Strong flattenings over hyperbolic manifolds of finite volume.
-/
import Canon.Hyperbolic.BlochInvariant.Proofs.Cusps
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Existence
import Canon.Lemmas.FiniteTypeFoundations.RefinedBlochInvariant.FlattenedClass

/-!
# Strong flattenings over hyperbolic manifolds of finite volume

Let a triangulated space be mapped to the compactification of an oriented complete hyperbolic
three-manifold of finite volume, with ideal straightenings of its tetrahedra.  Their shapes have
strong flattenings, and for maps of degree one the sum of the flattened symbols depends on the
manifold only.

## Main results

* `Hyperbolic.CompleteStructure.exists_isStrongFlattening`
* `Hyperbolic.HasDegreeOne.flatteningClass_eq_of_volume_lt_top`
-/

namespace Hyperbolic

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {K K' : OrderedGluing}
  {ε : Fin K.numTet → ℤ} {ε' : Fin K'.numTet → ℤ}

/-- **The ideal tetrahedra of every idealization have strong flattenings.** -/
theorem CompleteStructure.exists_isStrongFlattening (hΓ : S.IsOriented) (hS : S.volume < ⊤)
    {φ : K.Space → CuspCompactification S.Γ} (hφ : Continuous φ) (D : IdealizationData S.Γ K φ)
    (hε : K.IsOrientation ε) :
    ∃ F : Fin K.numTet → FlattenedBloch.Flattening, (∀ t, (F t).z = D.shape t) ∧
      FlattenedBloch.IsStrongFlattening K ε F :=
  let ⟨_, _, _, _, _, _, h⟩ := CompleteStructure.exists_isCuspCoordinates hΓ hS
  h.exists_flattenings hΓ hφ D hε

/-- **The element of the extended Bloch group is an invariant of the manifold**: it is the same for
all maps of degree one, idealizations and strong flattenings. -/
theorem HasDegreeOne.flatteningClass_eq_of_volume_lt_top
    {φ : C(K.Space, CuspCompactification S.Γ)} {φ' : C(K'.Space, CuspCompactification S.Γ)}
    (hφ : HasDegreeOne K ε φ) (hφ' : HasDegreeOne K' ε' φ') (hΓ : S.IsOriented) (hS : S.volume < ⊤)
    (I : IdealizationData S.Γ K φ) (I' : IdealizationData S.Γ K' φ')
    {F : Fin K.numTet → FlattenedBloch.Flattening} {F' : Fin K'.numTet → FlattenedBloch.Flattening}
    (hF : ∀ t, (F t).z = I.shape t) (hF' : ∀ t, (F' t).z = I'.shape t)
    (hs : FlattenedBloch.IsStrongFlattening K ε F)
    (hs' : FlattenedBloch.IsStrongFlattening K' ε' F') :
    FlattenedBloch.flatteningClass ε F = FlattenedBloch.flatteningClass ε' F' :=
  let ⟨_, _, _, _, _, _, h⟩ := CompleteStructure.exists_isCuspCoordinates hΓ hS
  let ⟨D⟩ := CompleteStructure.exists_admissibleData hΓ h
  hφ.flatteningClass_eq hφ' hΓ h D I I' hF hF' hs hs'

end Hyperbolic

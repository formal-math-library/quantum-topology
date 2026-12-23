import Canon.CobordismSingularities.Structured.Proofs.Collar.ClassDeform
import Canon.CobordismSingularities.Structured.Proofs.Collar.ClassDescent
import Canon.CobordismSingularities.Structured.Proofs.Collar.ClassPointCase

/-!
# Locality of the pairing into class configurations

Over a principal bundle on a Hausdorff CW complex the map from the orbits of configurations and
simplices of frames to the class configurations is local, also without wall, when the class
configurations glue over two open sets.

## Main results

* `CobordismSingularities.Collar.isLocal_classOrbitMap`, `isLocal_classLowerOrbitMap`.
-/

open CategoryTheory Simplicial Opposite Set HigherCat HigherBord Topology Canon.Bordism
open CobordismLow CobordismSingularities.Descent

noncomputable section

namespace CobordismSingularities.Collar

variable {n k : ℕ} {X : SingularityShape n (k + 1)} (hX : IsRotationStable X)
  {P B : Type} [TopologicalSpace P] [TopologicalSpace B] [T2Space B] [CWComplex (univ : Set B)]
  [MulAction (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P] {π : C(P, B)}
  (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) π)

include hX h in
/-- **The pairing is local** onto the class configurations. -/
theorem isLocal_classOrbitMap
    (hex : ∀ T U V : Set B, IsOpen U → IsOpen V → T ⊆ U ∪ V →
      Local.IsLocal (Local.Sub.homOfLE
        (overBase_cover_le (classPointBase π h.map_smul) (classConfigSub X P) U V T))) :
    Local.IsLocal (classOrbitMap hX P) := by
  let _ := configModObj hX
  have := configIsModHom hX
  exact isLocal_classConfigSub_of_descent h _ (mapsInto_classOrbitMap hX h.map_smul)
    (fun T p₀ ψ L hψ h₁ hL hL₀ hL₁ =>
      isLocal_overPoint_classOrbitMap hX h.map_smul hψ h₁ hL hL₀ hL₁) hex
    fun A V hAV L hLc hL hV hL₀ hL₁ hA =>
      isLocal_classConfigSub_of_deformation h.map_smul hAV hLc hL hV hL₀ hL₁ hA

include hX h in
/-- **The pairing is local** onto the class configurations without wall. -/
theorem isLocal_classLowerOrbitMap
    (hex : ∀ T U V : Set B, IsOpen U → IsOpen V → T ⊆ U ∪ V →
      Local.IsLocal (Local.Sub.homOfLE
        (overBase_cover_le (classPointBase π h.map_smul) (classLowerSub X P) U V T))) :
    Local.IsLocal (classLowerOrbitMap hX P) := by
  let _ := lowerModObj hX
  have := lowerIsModHom hX
  exact isLocal_classLowerSub_of_descent h _ (mapsInto_classLowerOrbitMap hX h.map_smul)
    (fun T p₀ ψ L hψ h₁ hL hL₀ hL₁ =>
      isLocal_overPoint_classLowerOrbitMap hX h.map_smul hψ h₁ hL hL₀ hL₁) hex
    fun A V hAV L hLc hL hV hL₀ hL₁ hA =>
      isLocal_classLowerSub_of_deformation h.map_smul hAV hLc hL hV hL₀ hL₁ hA

end CobordismSingularities.Collar

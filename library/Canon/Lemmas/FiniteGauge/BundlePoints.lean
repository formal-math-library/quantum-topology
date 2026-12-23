/-
Choices of points of a principal bundle: morphisms and pull-backs.
-/
import Canon.FiniteGauge.PullbackPoints
import Canon.FiniteGauge.Transgression

/-!
# Choices of points, morphisms and pull-backs

A morphism of principal bundles is determined by the images of a choice of a point in every
fibre, and along an injective map every choice of points of a pull-back is induced by a choice
of points of the bundle.
-/

universe v

open CategoryTheory

noncomputable section

namespace FiniteGauge

variable {Γ : Type v} [Group Γ] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

namespace PrincipalBundleB

/-- A morphism of principal bundles is determined by the images of a choice of a point in
every fibre. -/
theorem hom_ext_of_mapPoints_eq {P Q : PrincipalBundleB Γ X} (φ ψ : P ⟶ Q)
    (S : ∀ x, P.proj ⁻¹' {x}) (h : φ.mapPoints S = ψ.mapPoints S) : φ = ψ := by
  refine Hom.ext (funext fun p => ?_)
  have hp : P.proj p = P.proj (S (P.proj p) : P.TotalSpace) := (S (P.proj p)).2.symm
  obtain ⟨g, hg⟩ := P.isQuotientCoveringMap.apply_eq_iff_mem_orbit.mp hp
  have e : φ.toFun (S (P.proj p) : P.TotalSpace) = ψ.toFun (S (P.proj p) : P.TotalSpace) :=
    congrArg (fun S' : ∀ x, Q.proj ⁻¹' {x} => (S' (P.proj p) : Q.TotalSpace)) h
  have hg' : g • (S (P.proj p) : P.TotalSpace) = p := hg
  rw [← hg', φ.map_smul', ψ.map_smul', e]

/-- Along an injective map, every choice of points of the pull-back is induced by a choice of
points of the bundle. -/
theorem exists_pullbackPoints_eq (P : PrincipalBundleB Γ X) {ι : C(Y, X)}
    (hι : Function.Injective ι) (Sec : ∀ y, (P.pullback ι).proj ⁻¹' {y}) :
    ∃ S : ∀ x, P.proj ⁻¹' {x}, P.pullbackPoints ι S = Sec := by
  classical
  obtain ⟨S₀⟩ := P.nonempty_points
  -- the point of `P` under the chosen point of the pull-back
  let e : Y → P.TotalSpace := fun y =>
    ((Sec y : (P.pullback ι).TotalSpace) : {q : Y × P.TotalSpace // ι q.1 = P.proj q.2}).1.2
  have he : ∀ y, P.proj (e y) = ι y := fun y => by
    have h1 := ((Sec y : (P.pullback ι).TotalSpace) :
      {q : Y × P.TotalSpace // ι q.1 = P.proj q.2}).2
    have h2 : ((Sec y : (P.pullback ι).TotalSpace) :
      {q : Y × P.TotalSpace // ι q.1 = P.proj q.2}).1.1 = y := (Sec y).2
    rw [← h1, h2]
  let S : ∀ x, P.proj ⁻¹' {x} := fun x =>
    if h : ∃ y, ι y = x then ⟨e h.choose, (he _).trans h.choose_spec⟩ else S₀ x
  refine ⟨S, funext fun y => Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))⟩
  · exact ((Sec y).2 : _ = y).symm
  · have h : ∃ y', ι y' = ι y := ⟨y, rfl⟩
    have hy : h.choose = y := hι h.choose_spec
    change ((S (ι y) : P.proj ⁻¹' {ι y}) : P.TotalSpace) = e y
    simp only [S, dif_pos h]
    exact congrArg e hy

end PrincipalBundleB

end FiniteGauge

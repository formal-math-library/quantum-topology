/-
The signed count of the rigid triangles of a based multi-diagram.
-/
import Canon.FloerApplications.ContactIndependence.TriangleOrientation
import Canon.FloerAnalysis.TriangleMap
import Canon.Lemmas.FloerApplications.Based.MultiDiagram
import Canon.Lemmas.FloerApplications.Signs.Counts.UnitTriangular
import Canon.Lemmas.FloerApplications.Signs.Translate.OrientedIso

/-!
# The triangle map of a based multi-diagram

A move of a based diagram is followed by the signed count of the triangles of index zero through
one generator `θ` of the middle pair that are zero at every basepoint, as a map between the signed
hat complexes of the outer pairs.  An entry comes from a rigid triangle, and one to which exactly
one rigid triangle contributes is a unit as soon as that triangle has a sign.

## Main results

* `FarFloer.Based.hatTriangleMap`: the map.
* `FarFloer.Based.nonempty_rigidTriangles_of_hatTriangleMap_ne_zero`: its entries.
* `FarFloer.Based.isUnit_hatTriangleMap_single_apply`: the units.
-/

open Set Finsupp HeegaardFloer FloerAnalysis FarFloer.ContactIndependence
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Based

variable {n : ℕ} {D : MultiDiagram n} {i j l : Fin n}

variable (D i j l) in
/-- A class of triangles of index zero that is zero at the basepoints. -/
def IsHatTriangle {x θ v : SymmetricProductSpace D.Surface D.d}
    (ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x θ v) : Prop :=
  IsWFreeTriangle D.w ψ ∧
    ∀ μ, IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ ↔ μ = 0

variable
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {oab : CoherentOrientation 𝒥ab (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
  {obc : CoherentOrientation 𝒥bc (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
  {oac : CoherentOrientation 𝒥ac (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {G : Set (D.Generator i j)} (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
  (K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
  (θ : D.Generator j l)

/-- The signed count of the rigid triangles through `θ`, on all generators. -/
def hatTriangleMap : (↥(univ : Set (D.Generator i j)) →₀ ℤ) →ₗ[ℤ]
    (↥(univ : Set (D.Generator i l)) →₀ ℤ) :=
  linearCombination ℤ fun x =>
    ∑ᶠ v : ↥(univ : Set (D.Generator i l)),
      single v (o.signedCount K x.1 θ v.1 (IsHatTriangle D i j l))

variable [Finite (D.Generator i l)]

/-- The entries of the map. -/
theorem hatTriangleMap_single_apply (x : ↥(univ : Set (D.Generator i j)))
    (v : ↥(univ : Set (D.Generator i l))) :
    hatTriangleMap o K θ (single x 1) v =
      o.signedCount K x.1 θ v.1 (IsHatTriangle D i j l) := by
  classical
  have := Fintype.ofFinite ↥(univ : Set (D.Generator i l))
  simp [hatTriangleMap, finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply, single_apply]

variable {o K θ}

/-- An entry of the map comes from a rigid triangle. -/
theorem nonempty_rigidTriangles_of_hatTriangleMap_ne_zero
    {x : ↥(univ : Set (D.Generator i j))} {v : ↥(univ : Set (D.Generator i l))}
    (h : hatTriangleMap o K θ (single x 1) v ≠ 0) :
    (rigidTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K
      x.1.1 θ.1 v.1.1).Nonempty := by
  classical
  rw [hatTriangleMap_single_apply, TriangleOrientation.signedCount] at h
  obtain ⟨ψ, hψ⟩ := exists_ne_zero_of_finsum_mem_ne_zero (s := univ)
    ((finsum_mem_univ _).trans_ne h)
  obtain ⟨⟨hw, hμ⟩, hne⟩ := ite_ne_right_iff.1 hψ.2
  obtain ⟨u, hu, -⟩ := exists_ne_zero_of_finsum_mem_ne_zero hne
  exact ⟨u, ψ, hw, hμ, hu⟩

/-- **Units.**  An entry with one rigid triangle is `1` or `-1`, if that triangle has a sign. -/
theorem isUnit_hatTriangleMap_single_apply
    {x : ↥(univ : Set (D.Generator i j))} {v : ↥(univ : Set (D.Generator i l))}
    (hone : (rigidTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K
      x.1.1 θ.1 v.1.1).ncard = 1)
    (hsign : ∀ (ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x.1.1 θ.1 v.1.1), IsHatTriangle D i j l ψ →
          ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ, ∃ ε, o.HasTriangleSign K ψ u ε) :
    IsUnit (hatTriangleMap o K θ (single x 1) v) := by
  classical
  rw [hatTriangleMap_single_apply, TriangleOrientation.signedCount]
  refine Signs.isUnit_finsum_of_ncard_eq_one (fun ψ ψ' u hu hu' => ?_) ?_
    fun ψ hψ u hu => Signs.triangleSign_eq_one_or o (hsign ψ hψ u hu)
  · obtain ⟨h₁, rfl, -⟩ := hu
    obtain ⟨h₂, e₂, -⟩ := hu'
    exact e₂
  · refine (congrArg Set.ncard ?_).trans hone
    ext u
    simp only [mem_iUnion, rigidTriangles, IsHatTriangle, mem_ofPred_eq, exists_prop, and_assoc]

end FarFloer.Based

end

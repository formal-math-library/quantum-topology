/-
The signed count of the rigid triangles that meet neither kind of marked points.
-/
import Canon.FloerApplications.ContactIndependence.TriangleOrientation
import Canon.Lemmas.FloerApplications.Signs.Counts.UnitTriangular
import Canon.Lemmas.FloerApplications.Signs.Translate.OrientedIso
import Canon.Lemmas.FloerApplications.Signs.Triangle.LevelPassage

/-!
# The triangle map of a marked move

A move of a marked diagram is followed by the signed count of the triangles of index zero through
one generator `θ` of the middle pair that are zero at the basepoints and at the further points.
Its entries lie on triangles of index zero that vanish at both kinds of points, along which levels
differ alike, and an entry to which exactly one holomorphic triangle contributes is a unit as soon
as that triangle has a sign.

## Main results

* `FarFloer.Signs.blockedTriangleMap`: the map.
* `FarFloer.Signs.isTriangleStep_of_blockedTriangleMap_ne_zero`: its entries.
* `FarFloer.Signs.isUnit_blockedTriangleMap_single_apply`: the units.
-/

open Set Finsupp Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.Isotopy
open FarFloer.ContactIndependence
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

variable {D : PointedDiagram} (z : Finset D.Surface) {a b c : Fin D.d → Circle → D.Surface}

variable (D a b c) in
/-- A class of triangles of index zero that is zero at the basepoints and at the points `z`. -/
def IsBlockedTriangle {x θ v : SymmetricProductSpace D.Surface D.d}
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v) :
    Prop :=
  (∀ μ, IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ μ ↔ μ = 0) ∧
    (∀ i m, IsTriangleMultiplicity (D.w i) ψ m ↔ m = 0) ∧
    ∀ p ∈ z, ∀ m, IsTriangleMultiplicity p ψ m ↔ m = 0

variable
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {oab : CoherentOrientation 𝒥ab (torus (range ∘ a)) (torus (range ∘ b))}
  {obc : CoherentOrientation 𝒥bc (torus (range ∘ b)) (torus (range ∘ c))}
  {oac : CoherentOrientation 𝒥ac (torus (range ∘ a)) (torus (range ∘ c))}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {G : Set ↥(torus (range ∘ a) ∩ torus (range ∘ b))}
  (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
  (K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
  (θ : ↥(torus (range ∘ b) ∩ torus (range ∘ c)))

/-- The signed count of the rigid triangles through `θ` that meet neither kind of points. -/
def blockedTriangleMap : (↥(torus (range ∘ a) ∩ torus (range ∘ b)) →₀ ℤ) →ₗ[ℤ]
    (↥(torus (range ∘ a) ∩ torus (range ∘ c)) →₀ ℤ) :=
  linearCombination ℤ fun x =>
    ∑ᶠ v, single v (o.signedCount K x θ v (IsBlockedTriangle D z a b c))

variable [Finite ↥(torus (range ∘ a) ∩ torus (range ∘ c))]

/-- The entries of the map. -/
theorem blockedTriangleMap_single_apply (x : ↥(torus (range ∘ a) ∩ torus (range ∘ b)))
    (v : ↥(torus (range ∘ a) ∩ torus (range ∘ c))) :
    blockedTriangleMap z o K θ (single x 1) v =
      o.signedCount K x θ v (IsBlockedTriangle D z a b c) := by
  classical
  have := Fintype.ofFinite ↥(torus (range ∘ a) ∩ torus (range ∘ c))
  simp [blockedTriangleMap, finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply, single_apply]

variable {z o K θ}

/-- An entry of the map comes from a holomorphic triangle of a class zero at both kinds of
points. -/
theorem exists_triangle_of_blockedTriangleMap_ne_zero
    {x : ↥(torus (range ∘ a) ∩ torus (range ∘ b))} {v : ↥(torus (range ∘ a) ∩ torus (range ∘ c))}
    (h : blockedTriangleMap z o K θ (single x 1) v ≠ 0) :
    ∃ ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x.1 θ.1 v.1,
      IsBlockedTriangle D z a b c ψ ∧
        (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ).Nonempty := by
  classical
  rw [blockedTriangleMap_single_apply, TriangleOrientation.signedCount] at h
  obtain ⟨ψ, hψ⟩ := exists_ne_zero_of_finsum_mem_ne_zero (s := univ)
    ((finsum_mem_univ _).trans_ne h)
  obtain ⟨hP, hne⟩ := ite_ne_right_iff.1 hψ.2
  obtain ⟨u, hu, -⟩ := exists_ne_zero_of_finsum_mem_ne_zero hne
  exact ⟨ψ, hP, u, hu⟩

/-- **The entries lie on triangles of index zero that vanish at both kinds of points.** -/
theorem isTriangleStep_of_blockedTriangleMap_ne_zero (ha : IsDiagramFamily D a)
    (hb : IsDiagramFamily D b) (hc : IsDiagramFamily D c)
    (hz : ∀ p ∈ z, p ∉ circleSet a ∧ p ∉ circleSet b ∧ p ∉ circleSet c)
    {x : ↥(torus (range ∘ a) ∩ torus (range ∘ b))} {v : ↥(torus (range ∘ a) ∩ torus (range ∘ c))}
    (h : blockedTriangleMap z o K θ (single x 1) v ≠ 0) :
    IsTriangleStep D z a b c θ x.1 v.1 := by
  obtain ⟨ψ, ⟨hμ, hw, hz₀⟩, -⟩ := exists_triangle_of_blockedTriangleMap_ne_zero h
  obtain ⟨f, hf⟩ := HS.exists_isTriangleMultiplicities ψ
  have off : ∀ {p : D.Surface} {u : Fin D.d → Circle → D.Surface}, p ∉ circleSet u →
      ∀ k, p ∉ range (u k) := fun h k hk => h (mem_iUnion.2 ⟨k, hk⟩)
  refine ⟨ψ, f, (hμ 0).2 rfl, hf, ?_⟩
  rintro p (⟨i, rfl⟩ | hp)
  · exact (hw i _).1
      (hf _ (off (ha.w_notMem i)) (off (hb.w_notMem i)) (off (hc.w_notMem i)))
  · exact (hz₀ p hp _).1 (hf p (off (hz p hp).1) (off (hz p hp).2.1) (off (hz p hp).2.2))

/-- **Units.**  An entry with one holomorphic triangle of index zero that is zero at both kinds of
points is `1` or `-1`, if that triangle has a sign. -/
theorem isUnit_blockedTriangleMap_single_apply
    {x : ↥(torus (range ∘ a) ∩ torus (range ∘ b))} {v : ↥(torus (range ∘ a) ∩ torus (range ∘ c))}
    (hone : {u | ∃ ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
        x.1 θ.1 v.1, IsBlockedTriangle D z a b c ψ ∧
          u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ}.ncard = 1)
    (hsign : ∀ (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
        x.1 θ.1 v.1), IsBlockedTriangle D z a b c ψ →
          ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ, ∃ ε, o.HasTriangleSign K ψ u ε) :
    IsUnit (blockedTriangleMap z o K θ (single x 1) v) := by
  classical
  rw [blockedTriangleMap_single_apply, TriangleOrientation.signedCount]
  refine isUnit_finsum_of_ncard_eq_one (fun ψ ψ' u hu hu' => ?_) ?_
    fun ψ hψ u hu => triangleSign_eq_one_or o (hsign ψ hψ u hu)
  · obtain ⟨h₁, rfl, -⟩ := hu
    obtain ⟨h₂, e₂, -⟩ := hu'
    exact e₂
  · refine (congrArg Set.ncard ?_).trans hone
    ext u
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]

end FarFloer.Signs

end

/-
The counts of triangles as sums over homotopy classes.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep.LevelCount
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Formula (21) of Ozsváth and Szabó

* `FloerAnalysis.triangleLevelCount_eq_finsum_moduli`: the coefficient of a triangle map is the sum
  of the numbers `#M(ψ)` over the homotopy classes `ψ` with the given structure, index zero and the
  given multiplicity.
-/

open scoped Manifold ContDiff

open HeegaardFloer

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Set S} {p : S}
  {J : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {x y v : SymmetricProductSpace S d} {n : ℤ}

/-- **Formula (21).**  If the classes `ψ` with `Spin^c` structure `s` (any structure when none is
given), Maslov index zero and multiplicity `n` have finitely many holomorphic triangles together,
the count is the sum of the numbers `#M(ψ)` over these classes, modulo two. -/
theorem triangleLevelCount_eq_finsum_moduli (s : Option (TriangleSpinClass a b c))
    (hfin : (⋃ ψ ∈ {ψ : TriangleClass (torus a) (torus b) (torus c) x y v |
      (∀ t ∈ s, TriangleSpinClass.mk ψ = t) ∧ (∀ μ, IsTriangleIndex a b c ψ μ ↔ μ = 0) ∧
        ∀ k, IsTriangleMultiplicity p ψ k ↔ k = n},
      triangleModuli 𝓘(ℝ, Fin d → ℂ) J ψ).Finite) :
    triangleLevelCount a b c p J x y v n s =
      ∑ᶠ ψ ∈ {ψ : TriangleClass (torus a) (torus b) (torus c) x y v |
        (∀ t ∈ s, TriangleSpinClass.mk ψ = t) ∧ (∀ μ, IsTriangleIndex a b c ψ μ ↔ μ = 0) ∧
          ∀ k, IsTriangleMultiplicity p ψ k ↔ k = n},
        ((triangleModuli 𝓘(ℝ, Fin d → ℂ) J ψ).ncard : ZMod 2) := by
  set P : Set (TriangleClass (torus a) (torus b) (torus c) x y v) :=
    {ψ | (∀ t ∈ s, TriangleSpinClass.mk ψ = t) ∧ (∀ μ, IsTriangleIndex a b c ψ μ ↔ μ = 0) ∧
      ∀ k, IsTriangleMultiplicity p ψ k ↔ k = n}
  let U := triangleModuli 𝓘(ℝ, Fin d → ℂ) J (Tα := torus a) (Tβ := torus b) (Tγ := torus c)
    (x := x) (y := y) (v := v)
  have hcount : triangleLevelCount a b c p J x y v n s = ((⋃ ψ ∈ P, U ψ).ncard : ZMod 2) := by
    cases s <;> refine congrArg (fun V => ((Set.ncard V : ℕ) : ZMod 2)) (Set.ext fun u => ?_)
    · simp [P, U, and_assoc]
    · simp [P, U, and_assoc, eq_comm]
  have hdis : Pairwise fun ψ φ => Disjoint (U ψ) (U φ) := fun ψ φ hne =>
    Set.disjoint_left.2 fun u hu hu' => hne (hu.choose_spec.1.symm.trans hu'.choose_spec.1)
  have hsub : ∀ ψ ∈ P, U ψ ⊆ ⋃ ψ ∈ P, U ψ := fun ψ hψ => Set.subset_biUnion_of_mem hψ
  let I := {ψ ∈ P | (U ψ).Nonempty}
  have hI : I.Finite := by
    choose f hf using fun ψ : I => ψ.2.2
    have := hfin.to_subtype
    refine Set.finite_coe_iff.1 (Finite.of_injective
      (fun ψ => (⟨f ψ, hsub ψ ψ.2.1 (hf ψ)⟩ : ↥(⋃ ψ ∈ P, U ψ))) fun ψ φ h => ?_)
    by_contra hne
    have e : f ψ = f φ := congrArg Subtype.val h
    exact Set.disjoint_left.1 (hdis (Subtype.coe_injective.ne hne)) (hf ψ) (e ▸ hf φ)
  have hU : ⋃ ψ ∈ P, U ψ = ⋃ ψ ∈ I, U ψ := by
    refine (Set.iUnion₂_subset fun ψ hψ u hu => ?_).antisymm
      (Set.biUnion_mono (fun ψ h => h.1) fun _ _ => subset_rfl)
    exact Set.mem_biUnion (s := I) ⟨hψ, u, hu⟩ hu
  rw [hcount, hU, hI.ncard_biUnion (fun ψ h => hfin.subset (hsub ψ h.1)) fun ψ _ φ _ h => hdis h,
    Nat.cast_finsum_mem hI]
  refine finsum_mem_inter_support_eq' _ _ _ fun ψ hψ => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  by_contra he
  exact hψ (by simp [U, Set.not_nonempty_iff_eq_empty.1 he])

end FloerAnalysis

/-
Graph-like elements as a basis of the lattice, from a standard model of their skeins.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.TreeGraphVector
import Canon.Bridge.Proofs.GilmerMasbaum.VLinks
import Canon.WRT.IntegralLattice

/-!
# Graph-like elements in a standard model

Let a linear map carry the skeins of a thickened surface to the state space of the standard
handlebody, stacking to stacking, each loop of a lollipop tree to the loop round its hole and the
tree with halved loops to the vector of its coloured tree, and let an identification of this space
with that of the boundary carry the lattice of links coloured by powers of `v` to `S_p`.  Then a
basis of rescaled graph-like vectors of trees makes the vectors of the graph-like elements a basis
of `S_p`.

## Main results

* `WRT.exists_basis_lattice_of_model`.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Module

namespace WRT

open PointStateSpace
open Canon (bhmvStateSpace)
open Canon.BHMVPlanar (stateMul loopVector treeVector treeGraphVector vLattice)

variable {m g nV nE : ℕ} {A : ℂˣ} {δ : ℂ}
  {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {o : Manifold.Orientation (𝓡 2) F}
  {G : Skein.StripGraph F nV nE} {loop : Fin g → Fin nE}

/-- A product of powers of `c (z + 2)` times a skein, under a linear map that carries stacking to
stacking. -/
theorem apply_prod_pow_mul (Ψ : Skein.SkeinAlgebra o ℂ A →ₗ[ℂ] bhmvStateSpace ℂ A [g])
    (hΨ : ∀ x y : Skein.SkeinAlgebra o ℂ A, Ψ (x * y) = stateMul g ℂ A (Ψ x) (Ψ y)) (c : ℂ)
    (T : Fin g → Module.End ℂ (bhmvStateSpace ℂ A [g]))
    (z : Fin g → Skein.SkeinAlgebra o ℂ A)
    (hT : ∀ i, T i = stateMul g ℂ A (Ψ (z i)) + (2 : ℂ) • 1) (n : Fin g → ℕ)
    (y : Skein.SkeinAlgebra o ℂ A) : ∀ l : List (Fin g),
    Ψ ((l.map fun i => (c • (z i + 2)) ^ n i).prod * y) =
      c ^ (l.map n).sum • (l.map fun i => T i ^ n i).prod (Ψ y)
  | [] => by simp
  | i :: l => by
    have hone : ∀ w, Ψ ((c • (z i + 2)) * w) = c • T i (Ψ w) := fun w => by
      rw [smul_mul_assoc, map_smul, add_mul, map_add, hΨ, two_mul, map_add, hT]
      simp [two_smul]
    have hpow : ∀ (k : ℕ) (w : Skein.SkeinAlgebra o ℂ A),
        Ψ ((c • (z i + 2)) ^ k * w) = c ^ k • (T i ^ k) (Ψ w) := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        intro w
        rw [pow_succ', mul_assoc, hone, ih, map_smul, smul_smul, pow_succ' (T i),
          Module.End.mul_apply, pow_succ']
    rw [List.map_cons, List.prod_cons, mul_assoc, hpow, apply_prod_pow_mul Ψ hΨ c T z hT n y l,
      map_smul, smul_smul, List.map_cons, List.map_cons, List.prod_cons, Module.End.mul_apply,
      List.sum_cons, pow_add]

/-- **The graph-like elements are a basis of the lattice**, in a standard model of the skeins. -/
theorem exists_basis_lattice_of_model {p : ℕ}
    (hδA : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) (hδ0 : δ ≠ 0)
    {S : BordismB.ExtendedSurface} {τ : Canon.Bracketing} (π : Fin g ≃ Fin g)
    (E : lollipopColourings G loop p ≃ Canon.BHMVPlanar.TreeColouring τ m g)
    (hE : ∀ σ : lollipopColourings G loop p,
      (∀ t : Fin g, ((E σ).1.1 t : ℕ) = σ.1 (loop (π t))) ∧
        ∀ t : Fin g, (E σ).1.2.leafColour t = stickColour G loop σ.1 (π t))
    (Θ : bhmvStateSpace ℂ A [g] ≃ₗ[ℂ] PointStateSpace p A (BandedPoints.empty S))
    (hΘ : (vLattice (integralRing p A) A g).map (Θ.toLinearMap.restrictScalars (integralRing p A)) =
      lattice p A (BandedPoints.empty S))
    (Ψ : Skein.SkeinAlgebra o ℂ A →ₗ[ℂ] bhmvStateSpace ℂ A [g])
    (hΨ : ∀ x y : Skein.SkeinAlgebra o ℂ A, Ψ (x * y) = stateMul g ℂ A (Ψ x) (Ψ y))
    (hloop : ∀ i z, G.IsColouredSkein o A (Pi.single (loop i) 1) z →
      Ψ z = loopVector A hδ0 (π.symm i))
    (hhalf : ∀ (σ : lollipopColourings G loop p) (y : Skein.SkeinAlgebra o ℂ A),
      G.IsColouredSkein o A (halfStickColouring G loop σ.1) y →
        Ψ y = treeVector A hδ0 (E σ).halfLoops (E σ).1.2)
    (b : Basis (Canon.BHMVPlanar.TreeColouring τ m g) ℂ (bhmvStateSpace ℂ A [g]))
    (hb : ∀ x, b x = ((1 - (A : ℂ) ^ 2) ^ x.exponent)⁻¹ • treeGraphVector A hδ0 x)
    (hspan : Submodule.span (integralRing p A) (range b) = vLattice (integralRing p A) A g)
    (x : lollipopColourings G loop p → Skein.SkeinModule (Skein.thickenedOrientation o) ℂ A)
    (hx : ∀ σ : lollipopColourings G loop p, IsGraphLikeElement G loop o A σ (x σ)) :
    ∃ B : Basis (lollipopColourings G loop p) (integralRing p A)
        (lattice p A (BandedPoints.empty S)),
      ∀ σ : lollipopColourings G loop p,
        (B σ : PointStateSpace p A (BandedPoints.empty S)) = Θ (Ψ (x σ)) := by
  classical
  have hval : ∀ σ, Ψ (x σ) = b (E σ) := fun σ => by
    obtain ⟨-, z, y, hz, hy, he⟩ := hx σ
    obtain ⟨h1, h2⟩ := hE σ
    set n := fun i => σ.1 (loop i) - stickColour G loop σ.1 i / 2
    set T : Fin g → Module.End ℂ (bhmvStateSpace ℂ A [g]) :=
      fun i => stateMul g ℂ A (loopVector A hδ0 (π.symm i)) + (2 : ℂ) • 1
    rw [he, map_smul, List.ofFn_eq_map,
      apply_prod_pow_mul Ψ hΨ _ T z (fun i => by rw [hloop i _ (hz i)]) n y, hhalf σ y hy, hb,
      smul_smul]
    -- the factors in the order of the leaves
    have hperm : ((List.finRange g).map fun i => T i ^ n i).prod =
        (List.ofFn fun t : Fin g => (stateMul g ℂ A (loopVector A hδ0 t) + (2 : ℂ) • 1) ^
          (((E σ).1.1 t : ℕ) - (E σ).1.2.leafColour t / 2)).prod := by
      have hfun : (fun t : Fin g => (stateMul g ℂ A (loopVector A hδ0 t) + (2 : ℂ) • 1) ^
          (((E σ).1.1 t : ℕ) - (E σ).1.2.leafColour t / 2)) =
          (fun i => T i ^ n i) ∘ π := funext fun t => by
        simp only [T, n, Function.comp_apply, π.symm_apply_apply, h1, h2]
      rw [hfun, List.ofFn_eq_map, ← List.map_map]
      refine (List.Perm.map _ ?_).prod_eq' ?_
      · exact (List.perm_of_nodup_nodup_toFinset_eq ((List.nodup_finRange g).map π.injective)
          (List.nodup_finRange g) (by ext i; simp [π.surjective i])).symm
      · refine List.Pairwise.map _ (fun a b h => h) (List.pairwise_of_forall fun a b => ?_)
        simp only [T]
        exact (((Canon.BHMVPlanar.commute_stateMul_loopVector hδA hδ0 _ _).add_left
          ((Commute.one_left _).smul_left _)).add_right
            ((Commute.one_right _).smul_right _)).pow_pow _ _
    rw [hperm, treeGraphVector]
    congr 1
    have hsum : ∑ t : Fin g, (((E σ).1.1 t : ℕ) - (E σ).1.2.leafColour t / 2) = ∑ i, n i := by
      simp only [h1, h2]
      exact Equiv.sum_comp π n
    have hstick : ∑ t : Fin g, (E σ).1.2.leafColour t / 2 =
        ∑ i, stickColour G loop σ.1 i / 2 := by
      simp only [h2]
      exact Equiv.sum_comp π fun i => stickColour G loop σ.1 i / 2
    rw [lollipopFactor, Canon.BHMVPlanar.TreeColouring.exponent, hsum, hstick,
      ← Fin.sum_univ_def, inv_pow, inv_pow, ← mul_inv, ← pow_add, add_comm]
  let f := (Θ.toLinearMap.restrictScalars (integralRing p A))
  let v := (b.map Θ).reindex E.symm
  have hv : ∀ σ, v σ = Θ (b (E σ)) := fun σ => by simp [v]
  have hrange : Submodule.span (integralRing p A) (range v) =
      lattice p A (BandedPoints.empty S) := by
    rw [show range v = f '' range b by
        rw [show ⇑v = f ∘ b ∘ E from funext hv, range_comp, E.surjective.range_comp],
      Submodule.span_image, hspan]
    exact hΘ
  have hli : LinearIndependent (integralRing p A) v :=
    v.linearIndependent.restrict_scalars fun r s h =>
      Subtype.ext (by simpa [Subring.smul_def] using h)
  refine ⟨(Basis.span hli).map (LinearEquiv.ofEq _ _ hrange), fun σ => ?_⟩
  rw [Basis.map_apply, LinearEquiv.coe_ofEq_apply, Basis.span_apply]
  exact (hv σ).trans (congrArg Θ (hval σ).symm)

end WRT

end

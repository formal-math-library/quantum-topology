/-
The place of the trajectory in the sign of an intersection.
-/
import Canon.Geometry.Manifold.MorseTheory.ZPath

/-!
# The place of the trajectory in the sign of an intersection

The sign of an `i/i`-intersection is that of the frame `-ξ, D, A`, for a normal frame `D` of the
descending and a normal frame `A` of the ascending manifold. With the frame `D, A, -ξ` in its place
the sign is the same if the dimension of the fibre is even, and the opposite one if it is odd.
-/

open Bundle

namespace ComplementaryLemmas.ZPath

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The value of a form if the last vector is put first. -/
theorem map_append_last {n N : ℕ} (θ : V [⋀^Fin N]→ₗ[ℝ] ℝ) (u : Fin n → V) (x : V)
    (h : n + 1 = N) (h' : 1 + n = N) :
    θ (Fin.append u (fun _ : Fin 1 ↦ x) ∘ Fin.cast h.symm) =
      (-1) ^ n * θ (Fin.append (fun _ : Fin 1 ↦ x) u ∘ Fin.cast h'.symm) := by
  subst h
  have e1 : Fin.append u (fun _ : Fin 1 ↦ x) ∘ Fin.cast rfl = Fin.snoc u x :=
    Fin.append_right_eq_snoc _ _
  have e2 : Fin.append (fun _ : Fin 1 ↦ x) u ∘ Fin.cast h'.symm = Fin.cons x u := by
    rw [Fin.append_left_eq_cons]
    rfl
  rw [e1, e2, Fin.snoc_eq_cons_rotate, ← Function.comp_def, AlternatingMap.map_perm, sign_finRotate]
  simp [Units.smul_def]

/-- With the trajectory in the last place the sign of an `i/i`-intersection is the same if the
dimension `k + i` of the fibre is even, and the opposite one if it is odd. -/
theorem sign_last {B F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace B]
    {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] {ξ : TotalSpace F E → F} {α : PathSegment B} {t₀ : ℝ} {w₀ : F}
    {p q : Set (TotalSpace F E)} {k i : ℕ} {ωD : (ℝ × F) [⋀^Fin k]→ₗ[ℝ] ℝ}
    {ωA : (ℝ × F) [⋀^Fin i]→ₗ[ℝ] ℝ} (c : IICoorientation ξ α t₀ w₀ p q ωD ωA)
    (o : Orientation ℝ (ℝ × F) (Fin (Module.finrank ℝ (ℝ × F)))) :
    (SignType.sign (o.someVector (Fin.append (Fin.append c.normalD c.normalA)
      (fun _ : Fin 1 ↦ ((0 : ℝ), -ξ (pullbackChart α.toFun t₀ (t₀, w₀)))) ∘
        Fin.cast c.finrank_eq.symm)) : ℤ) = (-1) ^ (k + i) * c.sign o := by
  rw [map_append_last _ _ _ c.finrank_eq ((Nat.add_comm 1 (k + i)).trans c.finrank_eq),
    IICoorientation.sign]
  rcases Nat.even_or_odd (k + i) with h | h <;> simp [h.neg_one_pow, Left.sign_neg]

end ComplementaryLemmas.ZPath

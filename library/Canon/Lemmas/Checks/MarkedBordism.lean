/-
The marked bordisms of a closed framed manifold are its embeddings.
-/
import Canon.Lemmas.FurtherTheory.FramedFieldTheory.MarkedEmbedding
import Canon.PrTensor.FramedFieldTheory.StateSpace

/-!
# Marked bordisms and embeddings

In the proof of Proposition 8.17 of Calaque and Scheimbauer the space of bordisms diffeomorphic to
a given one is the quotient of a space of embeddings by the diffeomorphisms. For a closed framed
manifold `X` the points of the space of embeddings are the marked bordisms of `X`.

## Main results

* `Checks.MarkedBordism.exists_marked_iff`: a map from `X` to `ℝ^r × ℝ^n` is the embedding of a
  marked bordism, in `ℝ^∞ × ℝ^n`, exactly when it is a smooth embedding.
* `Checks.MarkedBordism.exists_marked_vertex_eq`: every bordism that is `X` lies under a marked
  one, and the marked ones above it are one free orbit of the diffeomorphisms of `X` that keep the
  framing.
-/

open Function CategoryTheory Opposite Simplicial HigherCat HigherCat.NUpleSimplicialSpace
open HigherBord PrTensor
open scoped Manifold ContDiff

namespace Checks.MarkedBordism

variable {n : ℕ} [NeZero n] (X : Manifold.ClosedTangentFramed (𝓡∂ n))

/-- A map from a closed framed manifold to `ℝ^r × ℝ^n` is, in `ℝ^∞ × ℝ^n`, the embedding of a marked
bordism exactly when it is smooth and injective with injective differentials. -/
theorem exists_marked_iff {r : ℕ} (j : X.carrier → (Fin r → ℝ) × (Fin n → ℝ)) :
    (∃ m : FramedBordism.Marked X,
        ∀ x, extendZeroProd m.dim n (m.embedding x) = extendZeroProd r n (j x)) ↔
      ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ j ∧ Function.Injective j ∧
        ∀ x, Function.Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x) := by
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨hs, hinj, hd, -⟩ := m.isMarking
    let s : ExtSimplex 0 := ExtSimplex.vertex 0
    have hinf : ∀ x, Total.toInf ((j x).1, (j x).2, s) =
        Total.toInf ((m.embedding x).1, (m.embedding x).2, s) := fun x =>
      Prod.ext (congrArg (fun t : (ℕ → ℝ) × (Fin n → ℝ) => t.1) (hm x).symm :)
        (Prod.ext (congrArg (fun t : (ℕ → ℝ) × (Fin n → ℝ) => t.2) (hm x).symm :) rfl)
    have hj : j = padProd m.dim r n ∘ m.embedding := funext fun x => eq_padProd_of_toInf_eq (hinf x)
    have hm' : m.embedding = padProd r m.dim n ∘ j :=
      funext fun x => eq_padProd_of_toInf_eq (hinf x).symm
    have hjs : ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ j := by
      rw [hj]
      exact (padProd m.dim r n).contMDiff.comp hs
    refine ⟨hjs, fun x y h => hinj ?_, fun x v w h => hd x ?_⟩
    · rw [hm', Function.comp_apply, Function.comp_apply, h]
    · rw [hm', mfderiv_padProd_comp m.dim (hjs.mdifferentiableAt (by simp)) v,
        mfderiv_padProd_comp m.dim (hjs.mdifferentiableAt (by simp)) w]
      exact congrArg _ h
  · rintro ⟨hj, hinj, hd⟩
    obtain ⟨p, hp, hm⟩ := FurtherTheory.FramedMarking.exists_isMarking_of_embedding
      (K := fun i : Fin n => loopIndex n (zeroIndex 1) (Fin.castLE (Nat.le_add_left n 1) i))
      (funext fun i => SimplexCategory.ext
        (len_loopIndex_of_lt n (zeroIndex 1) (Fin.castLE (Nat.le_add_left n 1) i) i.isLt))
      X.isTangentFraming.1 hj hinj hd
    exact ⟨⟨p, r, j, hp, hm⟩, fun _ => rfl⟩

/-- Every bordism that is the closed framed manifold `X` lies under a marked one, and two marked
ones above it differ by exactly one diffeomorphism of `X`, which keeps the framing. -/
theorem exists_marked_vertex_eq (p : (((PBordFrGamma n n).obj (1 : ℕ)).obj
      (op fun i : Fin n => loopIndex n (zeroIndex 1) (Fin.castLE (Nat.le_add_left n 1) i))) _⦋0⦌)
    (hp : PBordFrGamma.IsClosedFramedManifold p X.carrier X.framing) :
    (∃ m : FramedBordism.Marked X, m.vertex = p) ∧
      ∀ m m' : FramedBordism.Marked X, m.vertex = p → m'.vertex = p →
        ∃ e : X.carrier ≃ₘ^∞⟮𝓡∂ n, 𝓡∂ n⟯ X.carrier,
          (∀ x, extendZeroProd m'.dim n (m'.embedding (e x)) =
            extendZeroProd m.dim n (m.embedding x)) ∧
          (∀ x v, mfderiv (𝓡∂ n) (𝓡∂ n) e x (X.framing x v) = X.framing (e x) v) ∧
          ∀ e' : X.carrier → X.carrier, (∀ x, extendZeroProd m'.dim n (m'.embedding (e' x)) =
            extendZeroProd m.dim n (m.embedding x)) → e' = e := by
  constructor
  · obtain ⟨-, -, r, j, h₁, h₂, h₃, h₄, -, h₅⟩ := id hp
    exact ⟨⟨p, r, j, hp, h₁, h₂, h₃, h₄, h₅⟩, rfl⟩
  · rintro m m' rfl h
    exact FurtherTheory.FramedMarking.existsUnique_diffeomorph_of_isMarking m.isMarking
      (h ▸ m'.isMarking)

end Checks.MarkedBordism

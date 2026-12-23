/-
Two bordisms between unoriented bordisms on the same manifold which are not equivalent.
-/
import Canon.Bordism.Unoriented.TwoCylinder
import Canon.Bordism.Unoriented.TwoMappingCylinder
import Canon.Bordism.Unoriented.Monoidal
import Canon.Lemmas.Bordism.CylinderCollar

/-!
# The mapping cylinder of an exchange, without orientations

Let `S` be a bordism between empty manifolds, that is, a closed manifold.  The exchange of the
two copies of `S` in the disjoint union `S ⊔ S` is a diffeomorphism, and its mapping cylinder is
a bordism from `S ⊔ S` to itself, on the same manifold `[0, 1] × (S ⊔ S)` as the cylinder, with
the same collar of the source.

## Main definitions

* `Unoriented.BordismB.TwoBordism.swapCylinder S`: the mapping cylinder of the exchange.

## Main results

* `Unoriented.BordismB.TwoBordism.not_equiv_cylinder_swapCylinder`: when `S` has a point, the
  cylinder over `S ⊔ S` is not equivalent to the mapping cylinder of the exchange.
-/

namespace Unoriented

open scoped Manifold ContDiff
open _root_.BordismB

noncomputable section

namespace BordismB

namespace TwoBordism

variable {m : ℕ} {M N : ClosedManifold m}

/-- The mapping cylinder of the exchange of the two copies of `S` in `S ⊔ S`, for a bordism `S`
between empty manifolds, that is, a closed manifold: the cylinder `[0, 1] × (S ⊔ S)` whose target
face `{1} × (S ⊔ S)` is parametrised with the two copies exchanged. -/
def swapCylinder (S : BordismB M N) [IsEmpty M.carrier] [IsEmpty N.carrier] :
    TwoBordism (S.sum S) (S.sum S) :=
  mappingCylinder (S := S.sum S) (T := S.sum S)
    (Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier)
    ⟨1, one_pos, fun p _ => by rcases p.2 with x | x <;> exact isEmptyElim x⟩
    ⟨1, one_pos, fun p _ => by rcases p.2 with y | y <;> exact isEmptyElim y⟩

/-- The cylinder over two copies of a closed manifold with a point is not equivalent to the
mapping cylinder of their exchange: a diffeomorphism which respects the collars of the source
keeps each copy of `[0, 1] × S` in place, and then it cannot respect the collars of the target,
which are exchanged. -/
theorem not_equiv_cylinder_swapCylinder (S : BordismB M N) [IsEmpty M.carrier]
    [IsEmpty N.carrier] [Nonempty S.carrier] :
    ¬ (cylinder (S.sum S)).Equiv (swapCylinder S) := by
  rintro ⟨ψ, ε, hε, hs, ht, -, -⟩
  obtain ⟨x⟩ := ‹Nonempty S.carrier›
  have h0 : (Manifold.halfLineMk 0).1 0 < ε := by simpa [Manifold.halfLineMk] using hε
  let side : Set.Icc (0 : ℝ) 1 × (S.carrier ⊕ S.carrier) → Bool := fun q => q.2.isLeft
  have hside : Continuous side :=
    (continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩ :
      Continuous (Sum.isLeft : S.carrier ⊕ S.carrier → Bool)).comp continuous_snd
  let γ : Set.Icc (0 : ℝ) 1 → Bool := fun u => side (ψ (u, Sum.inl x))
  have hγ : Continuous γ :=
    hside.comp (ψ.continuous.comp (Continuous.prodMk_left (Sum.inl x : S.carrier ⊕ S.carrier)))
  have hconst : γ ⊥ = γ ⊤ := PreconnectedSpace.constant inferInstance hγ
  have hbot : cylinderInCollar (S.carrier ⊕ S.carrier) (Manifold.halfLineMk 0, Sum.inl x) =
      (⊥, Sum.inl x) :=
    Prod.ext (Subtype.ext ((cylinderInCollar_fst_eq_zero_iff _).2
      (Manifold.halfLineCoord_mk_of_nonneg le_rfl))) rfl
  have htop : cylinderOutCollar (S.carrier ⊕ S.carrier) (Manifold.halfLineMk 0, Sum.inl x) =
      (⊤, Sum.inl x) :=
    Prod.ext (Subtype.ext ((cylinderOutCollar_fst_eq_one_iff _).2
      (Manifold.halfLineCoord_mk_of_nonneg le_rfl))) rfl
  have h1 : ψ (⊥, Sum.inl x) = (⊥, Sum.inl x) := by
    have h := hs (Manifold.halfLineMk 0, Sum.inl x) h0
    rw [show (cylinder (S.sum S)).sourceCollar (Manifold.halfLineMk 0, Sum.inl x) =
      (⊥, Sum.inl x) from hbot] at h
    exact h.trans hbot
  have h2 : ψ (⊤, Sum.inl x) = (⊤, Sum.inr x) := by
    have h := ht (Manifold.halfLineMk 0, Sum.inl x) h0
    rw [show (cylinder (S.sum S)).targetCollar (Manifold.halfLineMk 0, Sum.inl x) =
      (⊤, Sum.inl x) from htop] at h
    refine h.trans ?_
    exact Prod.ext (Subtype.ext ((cylinderOutCollar_fst_eq_one_iff _).2
      (Manifold.halfLineCoord_mk_of_nonneg le_rfl))) rfl
  have hb : γ ⊥ = true := by
    show side (ψ (⊥, Sum.inl x)) = true
    rw [h1]
    rfl
  have ht' : γ ⊤ = false := by
    show side (ψ (⊤, Sum.inl x)) = false
    rw [h2]
    rfl
  rw [hb, ht'] at hconst
  exact Bool.noConfusion hconst

end TwoBordism

end BordismB

end

end Unoriented

import Canon.AlgebraicGeometry.Adic.AdicSpace
import Canon.AlgebraicGeometry.Adic.AdicSpace.StalkValuation.GermWell
import Canon.AlgebraicGeometry.Adic.AdicSpace.StalkValuation.Milestone
import Canon.AlgebraicGeometry.Adic.AdicSpace.StalkValuation.PsiLane
import Canon.AlgebraicGeometry.Adic.AdicSpace.StalkValuation.Steps
import Canon.AlgebraicGeometry.Adic.GenericFiber
import Canon.AlgebraicGeometry.Adic.ValuedRingedSpace

/-!
# Affinoid adic spaces and adic spaces inside the category `(V)`

For a sheafy Huber pair `(A, A⁺)` the adic spectrum, its structure sheaf and the valuations of its
points on the stalks form an object `Spa.valuedSpace` of the category `(V)`; an object of `(V)` is
an adic space (`AlgebraicGeometry.ValuedRingedSpace.IsAdicSpace`) when it is covered by opens
whose restricted triples are isomorphic in `(V)` to such objects.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe u

variable {A : Type u} [CommRing A] [TopologicalSpace A]

namespace StalkValuation

variable {P : HuberPair A}

/-- For `x ∈ U(T/s)` the map `A(T/s) → K_x` is continuous, whatever proof of `s ≠ 0` in `K_x`. -/
theorem psi_continuous (x : Spa P) (p : Spa.RationalPresentation A) : H_psi_continuous x p :=
  H9_step_holds P H_toK_continuous_holds x p

/-- The comparison `|a(x)| ≤ |b(x)|` of two germs may be read on any pair of representatives and
any rational neighbourhood of `x` inside their domain. -/
theorem stalkRel_iff (x : Spa P) : H_stalkRel_iff x :=
  stalkRel_iff_step_holds P
    (H11_step_holds P (H_basis_holds P) H_isUnit_s_holds psi_continuous
      fun x p r c hc hT => H_psiHat_refine_holds x p r c hc hT) x

/-- The valuations on the stalks of `Spa(A, A⁺)` are continuous in the sense of `(V)`: for a
section `b` over an open `U ∋ x`, the sections `a` over `U` with `|a(x)| < |b(x)|` form an open
subset of `𝒪(U)`, the preimage of an open ball of the residue field of `x`. -/
theorem isOpen_not_stalkRel (x : Spa P) (U : Opens (TopCat.of (Spa P))) (hx : x ∈ U)
    (b : (Spa.structurePresheaf P).obj (op U)) :
    IsOpen {a : (Spa.structurePresheaf P).obj (op U) |
      ¬ stalkRel x (germ U x hx b) (germ U x hx a)} := by
  obtain ⟨p, hxp, hpU⟩ := H_basis_holds P U U.isOpen x hx
  have hS : {a : (Spa.structurePresheaf P).obj (op U) |
      ¬ stalkRel x (germ U x hx b) (germ U x hx a)} =
      (fun a : (Spa.structurePresheaf P).obj (op U) =>
        ev x p hpU (H_isUnit_s_holds x p hxp) (psi_continuous x p hxp (H_isUnit_s_holds x p hxp))
          a) ⁻¹' {y : K x | vK x y < vAt H_isUnit_s_holds psi_continuous p hpU hxp b} :=
    Set.ext fun a =>
      ((rel_iff H_isUnit_s_holds psi_continuous stalkRel_iff hx b a p hpU hxp).not).trans not_le
  rw [hS]
  exact (isOpen_vK_lt x _).preimage (ev_continuous x p hpU _ _)

end StalkValuation

namespace Spa

open StalkValuation in
/-- The affinoid adic space `Spa(A, A⁺)` of a sheafy Huber pair `(A, A⁺)`, as an object of `(V)`:
the adic spectrum with its structure sheaf of topological rings and, on the stalk at each point
`x`, the valuation `f ↦ |f(x)|` that extends `x` by continuity from `A` to the rings `A⟨T/s⟩` of
the rational neighbourhoods of `x`.
See more: scholze-weinstein-berkeley p.30
Convention: a valuation up to equivalence is recorded as the relation `|a| ≤ |b|` it induces. -/
def valuedSpace (P : HuberPair A) (hP : P.IsSheafy) :
    AlgebraicGeometry.ValuedRingedSpace.{u} where
  carrier := TopCat.of (Spa P)
  presheaf := structurePresheaf P
  IsSheaf := hP
  valuation x :=
    { vle := stalkRel x
      vle_total := stalkRel_total (H_basis_holds P) H_isUnit_s_holds psi_continuous stalkRel_iff x
      vle_trans := stalkRel_trans (H_basis_holds P) H_isUnit_s_holds psi_continuous stalkRel_iff x
      vle_add := stalkRel_add (H_basis_holds P) H_isUnit_s_holds psi_continuous stalkRel_iff x
      mul_vle_mul_left :=
        stalkRel_mul_left (H_basis_holds P) H_isUnit_s_holds psi_continuous stalkRel_iff x
      vle_mul_cancel :=
        stalkRel_mul_cancel (H_basis_holds P) H_isUnit_s_holds psi_continuous stalkRel_iff x
      not_vle_one_zero :=
        stalkRel_not_one_zero (H_basis_holds P) H_isUnit_s_holds psi_continuous stalkRel_iff x
      vle_mul_comm :=
        stalkRel_mul_comm (H_basis_holds P) H_isUnit_s_holds psi_continuous stalkRel_iff x }
  isOpen_vlt x U hx b := isOpen_not_stalkRel x U hx b

end Spa

namespace AlgebraicGeometry.ValuedRingedSpace

/-- An object `X` of `(V)` is an adic space when every point of `X` has an open neighbourhood `U`
such that the restricted triple `(U, 𝒪_X|_U, (|·(x)|)_{x ∈ U})` is isomorphic in `(V)` to the
affinoid adic space `Spa(A, A⁺)` of some sheafy Huber pair `(A, A⁺)`.
See more: scholze-weinstein-berkeley p.30
See more: scholze-weinstein-berkeley p.29
See more: scholze-weinstein-berkeley p.30
Convention: the Huber pairs of the cover live in the universe of the space `X`. -/
def IsAdicSpace (X : ValuedRingedSpace.{u}) : Prop :=
  ∀ x : X.carrier, ∃ U : Opens X.carrier, x ∈ U ∧
    ∃ (A : Type u) (_ : CommRing A) (_ : TopologicalSpace A) (P : HuberPair A) (hP : P.IsSheafy),
      Nonempty (X.restrict U ≅ Spa.valuedSpace P hP)

end AlgebraicGeometry.ValuedRingedSpace

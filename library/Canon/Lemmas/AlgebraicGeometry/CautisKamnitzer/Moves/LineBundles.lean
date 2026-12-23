/-
The isomorphisms induced by `z` between the successive quotients of related chains.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Moves.Relations

/-!
# Successive quotients of related chains

`z` identifies the successive quotients of the longer chain of a cap with those of the shorter one,
two steps lower; this is the isomorphism of line bundles used in every invariance move.

## Main results

* `Submodule.comapQuotientEquiv`: a linear map identifies a quotient of preimages.
* `CautisKamnitzer.Chain.CapRel.quotientEquiv`
-/

noncomputable section

namespace Submodule

variable {R M M' : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

/-- A linear map identifies the quotient of two preimages with the quotient of the submodules, if
the larger lies in its image. -/
def comapQuotientEquiv (f : M →ₗ[R] M') (S T : Submodule R M') (hT : T ≤ LinearMap.range f) :
    (T.comap f ⧸ (S.comap f).comap (T.comap f).subtype) ≃ₗ[R] T ⧸ S.comap T.subtype :=
  (quotEquivOfEq _ _ (show (S.comap f).comap (T.comap f).subtype =
      LinearMap.ker ((S.comap T.subtype).mkQ ∘ₗ f.restrict (p := T.comap f) (q := T) fun _ h => h)
    from ext fun x => by
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, mkQ_apply, Quotient.mk_eq_zero,
        mem_comap, subtype_apply, LinearMap.coe_restrict_apply])).trans
    (LinearMap.quotKerEquivOfSurjective _ fun y => by
      obtain ⟨⟨v, hv⟩, rfl⟩ := (S.comap T.subtype).mkQ_surjective y
      obtain ⟨u, rfl⟩ := hT hv
      exact ⟨⟨u, hv⟩, rfl⟩)

/-- The identification sends the class of a vector to that of its image. -/
theorem comapQuotientEquiv_mk (f : M →ₗ[R] M') (S T : Submodule R M')
    (hT : T ≤ LinearMap.range f) (x : T.comap f) :
    comapQuotientEquiv f S T hT (Quotient.mk x) = Quotient.mk ⟨f x, x.2⟩ :=
  rfl

/-- Equal pairs of submodules have isomorphic quotients. -/
def subquotientEquivOfEq {S S' T T' : Submodule R M} (hT : T = T') (hS : S = S') :
    (T ⧸ S.comap T.subtype) ≃ₗ[R] T' ⧸ S'.comap T'.subtype :=
  Quotient.equiv _ _ (LinearEquiv.ofEq T T' hT) <| by
    subst hT hS
    exact map_id _

end Submodule

namespace CautisKamnitzer

open Submodule

variable {A : Type} [CommRing A] {N n j : ℕ}

namespace Chain

/-- The successive quotient `L (k+1) / L k` of a chain. -/
abbrev successiveQuotient (L : Chain A N n) (k : ℕ) : Type :=
  L.member (k + 1) ⧸ (L.member k).comap (L.member (k + 1)).subtype

/-- `z` identifies the successive quotient `k + 2` of the longer chain of a cap with the successive
quotient `k` of the shorter one. -/
def CapRel.quotientEquiv {M : Chain A N n} {L : Chain A N (n + 2)} (h : CapRel j M L)
    (hN : n + 2 ≤ N) {k : ℕ} (hk : j ≤ k) (hkn : k + 1 ≤ n) :
    L.successiveQuotient (k + 2) ≃ₗ[A] M.successiveQuotient k :=
  (subquotientEquivOfEq (h.2 (k + 1) (by omega) hkn) (h.2 k hk (by omega))).trans
    (comapQuotientEquiv (shift A N) (M.member k) (M.member (k + 1))
      (M.member_le_range_shift hkn (by omega)))

end Chain

end CautisKamnitzer

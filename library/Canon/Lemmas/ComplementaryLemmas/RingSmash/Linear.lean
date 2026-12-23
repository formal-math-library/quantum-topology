import Canon.Lemmas.ComplementaryLemmas.OrthogonalPairing.SmashAction
import Canon.Lemmas.ComplementaryLemmas.RingSmash.Functoriality

/-!
# Maps from a smash product of spectra to one of ring spectra

A map `η : X → F` from a spectrum to a ring spectrum gives the map `E ∧ η : E ∧ X → E ∧ F`, for a
ring spectrum `E`.  On homotopy groups it is linear over `π_*E`.

## Main definitions

* `ComplementaryLemmas.RingSmashProduct.extend`: the map `E ∧ η`.

## Main results

* `ComplementaryLemmas.RingSmashProduct.naiveMap_extend_smul`: it is linear.
-/

open CategoryTheory FurtherTheory FurtherNotions
open OrthogonalSpectrum (Bimorphism)
open ComplementaryLemmas.OrthogonalPairing

noncomputable section

namespace ComplementaryLemmas.RingSmashProduct

variable {E F : OrthogonalRing} {X : OrthogonalSpectrum.{0}} (P : RingSmashProduct E F)
  (S : OrthogonalSpectrum.SmashProduct E.toMatrixGroupSpectrum X) (η : X ⟶ F.toMatrixGroupSpectrum)

/-- The map `E ∧ η : E ∧ X → E ∧ F` of a map `η` from a spectrum `X` to a ring spectrum `F`. -/
def extend : S.spectrum ⟶ P.ring.toMatrixGroupSpectrum :=
  Classical.choose ((S.universal _ P.convenient).2
    ((productPairing P.inl P.inr).precomp (𝟙 _) η))

theorem extend_map (n m k : ℕ) (h : n + m = k) (x : E.X n) (y : X.X m) :
    (P.extend S η).f k (S.ι.map n m k h x y) =
      P.ring.μ n m k h (P.inl.f n x) (P.inr.f m (η.f m y)) :=
  congrArg (fun b => b.map n m k h x y) (Classical.choose_spec ((S.universal _ P.convenient).2
    ((productPairing P.inl P.inr).precomp (𝟙 _) η)))

/-- `(E ∧ η)(e z) = e (E ∧ η)(z)`. -/
theorem extend_smashAction (n m k : ℕ) (h : n + m = k) (e : E.X n) (z : S.spectrum.X m) :
    (P.extend S η).f k ((smashAction S).map n m k h e z) =
      P.ring.μ n m k h (P.inl.f n e) ((P.extend S η).f m z) := by
  obtain ⟨a, b, h', C, x, y, rfl⟩ := exists_eq_act_map S z
  have h1 := P.ring.μ_equivariant n m k h 1 C (OrthogonalSmash.blockSum h 1 C) rfl (P.inl.f n e)
    (P.ring.μ a b m h' (P.inl.f a x) (P.inr.f b (η.f b y)))
  rw [P.ring.act_one] at h1
  subst h'
  rw [smashAction_act_map S h rfl rfl (by omega), (P.extend S η).f_act, (P.extend S η).f_act,
    extend_map, extend_map, P.inl.f_μ, h1, P.ring.μ_assoc]

/-- The homomorphisms of homotopy groups of `E ∧ η` are **linear** over `π_*E`. -/
theorem naiveMap_extend_smul {k l : ℤ} (x : HomotopyPiece E k)
    (y : S.spectrum.naiveHomotopyGroup l) :
    naiveMap (P.extend S η) (k + l) (homotopyPairing (smashAction S) k l x y) =
      HomotopyPiece.pairing P.ring k l (naiveMap P.inl.toHom k x)
        (naiveMap (P.extend S η) l y) := by
  have h : (smashAction S).postcomp (P.extend S η) =
      (productPairing (𝟙 P.ring) (𝟙 P.ring)).precomp P.inl.toHom (P.extend S η) :=
    OrthogonalSmash.bimorphism_ext (funext fun n => funext fun m => funext fun k => funext fun h =>
      funext fun e => funext fun z => P.extend_smashAction S η n m k h e z)
  refine (naiveMap_homotopyPairing (smashAction S) (P.extend S η) x y).trans ?_
  rw [h]
  exact (homotopyPairing_precomp _ P.inl.toHom (P.extend S η) x y).trans (homotopyPairing_mul _ _)

end ComplementaryLemmas.RingSmashProduct

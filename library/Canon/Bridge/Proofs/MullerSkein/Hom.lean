import Canon.Bridge.Proofs.MullerSkein.Product
import Canon.Other.Proofs.Skein.Marked.MullerAlgebra
import Canon.Skein.MullerAlgebra

/-!
# The homomorphism from the algebra of links to the skein algebra

Given the exchange law and the local relations of the classes of links, the class of a link by its
lifts descends to a homomorphism from the Muller skein algebra of links with crossing data to the
skein algebra of the marked surface.

## Main definitions and results

* `Canon.MarkedSurface.HasLiftExchange.liftHom`, `Canon.MarkedSurface.HasLiftExchange.liftHom_mk`;
* `Canon.MarkedSurface.HasLiftExchange.liftHom_surjective`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.MarkedSurface

namespace HasLiftExchange

variable {S : MarkedSurface} {hS : S.BoundaryMarked}
  {o : _root_.Manifold.Orientation (𝓡∂ 2) S.carrier} {R : Type*} [CommRing R] {v : Rˣ}

/-- The homomorphism which sends a link to the class of its lifts, from the exchange law and the
three local relations. -/
def liftHom (hex : HasLiftExchange hS o v)
    (hK : ∀ L LA LB, Link.IsKauffmanTriple L LA LB → liftValue hS o v L =
      ((v ^ (2 : ℤ) : Rˣ) : R) • liftValue hS o v LA +
        ((v ^ (-2 : ℤ) : Rˣ) : R) • liftValue hS o v LB)
    (hU : ∀ L L', Link.IsUnknotRemoval L L' → liftValue hS o v L =
      (-((v ^ (4 : ℤ) : Rˣ) : R) - ((v ^ (-4 : ℤ) : Rˣ) : R)) • liftValue hS o v L')
    (hM : ∀ L : Link S, L.HasMonogon → liftValue hS o v L = 0) :
    MullerAlgebra S R v →ₐ[R]
      _root_.Skein.MullerSkein o (S.marked : Set S.carrier) R (v ^ 2) :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (liftValue hS o v), fun a b hab => by
    rcases hab with ⟨L, L', h, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨X, Y, L, h, rfl, rfl⟩ |
      ⟨L, L', h, rfl, rfl⟩ | ⟨L, LA, LB, h, rfl, rfl⟩ | ⟨L, L', h, rfl, rfl⟩ | ⟨L, h, rfl, rfl⟩
    · simpa using hex.liftValue_eq_of_isHomotopic h
    · simpa using liftValue_empty (hS := hS) (o := o) (v := v)
    · simpa using hex.liftValue_mul h
    · simpa using hex.liftValue_eq_smul_of_sameCrossings h
    · simpa using hK L LA LB h
    · simpa using hU L L' h
    · simpa using hM L h⟩

/-- The homomorphism on the class of a link. -/
@[simp] lemma liftHom_mk (hex : HasLiftExchange hS o v) (hK hU hM) (L : Link S) :
    hex.liftHom hK hU hM (MullerAlgebra.mk R v L) = liftValue hS o v L := by
  simp [liftHom, MullerAlgebra.mk]

/-- The homomorphism is surjective when the class of every tangle is a multiple of the class of
a lift. -/
theorem liftHom_surjective (hex : HasLiftExchange hS o v) (hK hU hM)
    (hsurj : ∀ T : _root_.Skein.MarkedTangle (𝓡∂ 2) (S.marked : Set S.carrier),
      ∃ (L : Link S) (h : Fin L.numCurves → ℝ → ℝ) (r : ℝ) (H : IsLiftHeight L h r) (c : R),
        _root_.Skein.MullerSkein.mk o _ R (v ^ 2) T = c • liftClass hS o v H) :
    Function.Surjective (hex.liftHom hK hU hM) := by
  intro x
  refine Submodule.Quotient.induction_on _ x fun f => ?_
  induction f using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add f g hf hg =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    exact ⟨a + b, by rw [map_add, ha, hb]; rfl⟩
  | single T c =>
    obtain ⟨T, rfl⟩ := Quot.exists_rep T
    obtain ⟨L, h, r, H, d, hd⟩ := hsurj T
    refine ⟨(c * d * ((v ^ liftExponent L h)⁻¹ : Rˣ)) • MullerAlgebra.mk R v L, ?_⟩
    rw [map_smul, liftHom_mk, hex.liftValue_eq_smul_mk H, smul_smul, mul_assoc, Units.inv_mul,
      mul_one, mul_smul, ← hd]
    show c • Submodule.Quotient.mk (Finsupp.single _ (1 : R)) = Submodule.Quotient.mk _
    refine (Submodule.Quotient.mk_smul _ c _).symm.trans (congrArg _ ?_)
    exact (Finsupp.smul_single c _ _).trans (by rw [smul_eq_mul, mul_one])

end HasLiftExchange

end Canon.MarkedSurface

end

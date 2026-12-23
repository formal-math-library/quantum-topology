/-
The integral lattices of surfaces whose banded points may have odd colours.
-/
import Canon.Lemmas.FurtherNotions.GilmerMasbaum.Proofs.ClosedComponents
import Canon.Lemmas.FurtherNotions.GilmerMasbaum.Proofs.LocalizedValues
import Canon.Lemmas.FurtherNotions.GilmerMasbaum.Proofs.OddLattice
import Canon.Lemmas.FurtherNotions.GilmerMasbaum.SubringSpan
import Canon.Lemmas.WRT.PointStateSpace.RationalForm
import Canon.FurtherNotions.GilmerMasbaum.OddColours.Statements
import Canon.WRT.IntegralLattice.Proofs.Invariance

/-!
# The integral lattices for odd colours

* `FurtherNotions.GilmerMasbaum.lattice_free_and_invariant_proved`: the lattice of a connected surface
  with banded points of any colours of even sum is free, its bases are bases of the space of the
  theory, and the extended mapping classes preserve it.
-/

open scoped Manifold ContDiff
open BordismB Module Set WRT WRT.PointStateSpace

namespace FurtherNotions.GilmerMasbaum

/-- **The integral lattice of a surface whose banded points may have odd colours**: freeness, full
rank and invariance under the extended mapping classes.

Route: the source writes down a graph-like basis of the lattice.  Departure: no basis is written
down.  Two banded points of a connected surface lie on one arc (`exists_isWideInterval`), and the
space is the direct sum of those with one point instead of the two, over the colours admissible with
theirs, and so is the lattice (`FurtherTheorems.GraphLikeBasis.IsWideEquiv.exists_forkMaps`).  So by
induction on the number of points the lattice is free (`free_connectedLattice`), as it is for even
colours (`WRT.exists_basis_lattice_proved`).  Every 3-manifold with the surface as boundary has the
vector of a connected one times the invariant of a closed manifold (`exists_mk_eq_smul_mk`), which
lies in `O_p[1/p]` (`mem_localizedRing_of_isExtendedValue`) and in `K`
(`WRT.IsExtendedValue.mem_coefficientField`), and vectors independent over `K` are independent over
`ℂ` (`WRT.PointStateSpace.linearIndependent_of_rationalForm`); so a basis of the lattice is one of
the larger modules.  As in the source, the extended mapping classes carry vectors of 3-manifolds to
vectors of 3-manifolds (`WRT.existsUnique_operator_image_lattices`). -/
theorem lattice_free_and_invariant_proved (p : ℕ) (hp : p.Prime) (hodd : Odd p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (S : ExtendedSurface)
    [ConnectedSpace S.surface.carrier] (P : BandedPoints S) (hP : ∀ i, P.colour i + 2 ≤ p)
    (hs : Even (∑ i, P.colour i)) :
    (5 ≤ p →
      Module.Free (integralRing p A) (lattice p A P) ∧
      Module.Finite (integralRing p A) (lattice p A P) ∧
      Module.Free (localizedRing p A) (localizedForm p A P) ∧
      Module.finrank (integralRing p A) (lattice p A P) =
        Module.finrank (localizedRing p A) (localizedForm p A P) ∧
      ∀ (n : ℕ) (b : Module.Basis (Fin n) (integralRing p A) (lattice p A P)),
        (∃ b' : Module.Basis (Fin n) (localizedRing p A) (localizedForm p A P),
          ∀ i, (b' i : PointStateSpace p A P) = b i) ∧
        ∃ b' : Module.Basis (Fin n) (coefficientField p A) (rationalForm p A P),
          ∀ i, (b' i : PointStateSpace p A P) = b i) ∧
    ∀ (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
      (hf : S.surface.orientation.Preserves S.surface.orientation f), P.IsPreserved f →
      ∀ n : ℤ, (∃! T, IsMappingClassOperator p A P f hf n T) ∧
        ∀ T, IsMappingClassOperator p A P f hf n T →
          T '' (lattice p A P : Set (PointStateSpace p A P)) = lattice p A P := by
  refine ⟨fun hp₅ => ?_, fun f hf hfP n =>
    ⟨(existsUnique_operator_image_lattices hp hodd hA hf hfP n).1,
      fun T hT => ((existsUnique_operator_image_lattices hp hodd hA hf hfP n).2 T hT).1⟩⟩
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hL : lattice p A P = connectedLattice p A P := lattice_eq_span_connected p A P
  obtain ⟨hfree, hfin⟩ := free_connectedLattice hp hp₅ hA P hP hs
  rw [← hL] at hfree hfin
  have key : ∀ (n : ℕ) (b : Module.Basis (Fin n) (integralRing p A) (lattice p A P)),
        (∃ b' : Module.Basis (Fin n) (localizedRing p A) (localizedForm p A P),
          ∀ i, (b' i : PointStateSpace p A P) = b i) ∧
        ∃ b' : Module.Basis (Fin n) (coefficientField p A) (rationalForm p A P),
          ∀ i, (b' i : PointStateSpace p A P) = b i := by
    intro n b
    let v : Fin n → PointStateSpace p A P := fun i => b i
    have hv : LinearIndependent (integralRing p A) v :=
      b.linearIndependent.map' (lattice p A P).subtype (Submodule.ker_subtype _)
    have hspan : Submodule.span (integralRing p A) (range v) = connectedLattice p A P := by
      rw [show range v = (lattice p A P).subtype '' range b from range_comp _ _,
        ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype, hL]
    have hUW : {v | ∃ F : PointFilling P, ConnectedSpace F.2.1.toBordismB.carrier ∧ mk p A F = v} ⊆
        range (mk p A (P := P)) := fun _ ⟨F, _, h⟩ => ⟨F, h⟩
    have hmk : ∀ w ∈ range (mk p A (P := P)), ∃ x ∈ localizedRing p A, x ∈ coefficientField p A ∧
        ∃ u ∈ {v | ∃ F : PointFilling P, ConnectedSpace F.2.1.toBordismB.carrier ∧ mk p A F = v},
          x • u = w := by
      rintro _ ⟨F, rfl⟩
      obtain ⟨R, L, x, G, hx, hG, h⟩ := exists_mk_eq_smul_mk (by omega : 3 ≤ p) hA
        (kappa_ne_zero hodd (by omega) A hA) F
      exact ⟨x, mem_localizedRing_of_isExtendedValue hp2 hA hx, hx.mem_coefficientField hp2 hA, _,
        ⟨G, hG, rfl⟩, h.symm⟩
    obtain ⟨b', hb'⟩ := exists_basis_span_closure hspan hUW hv fun w hw => by
      obtain ⟨x, -, hx, h⟩ := hmk w hw
      exact ⟨x, hx, h⟩
    exact ⟨exists_basis_span hspan hUW (linearIndependent_of_rationalForm hp2 hA
      (fun i => hb' i ▸ (b' i).2) (linearIndependent_closure hv)) integralRing_le_localizedRing
      fun w hw => by
        obtain ⟨x, hx, -, h⟩ := hmk w hw
        exact ⟨x, hx, h⟩, b', hb'⟩
  obtain ⟨⟨b, -⟩, -⟩ := key _ (finBasis (integralRing p A) (lattice p A P))
  exact ⟨hfree, hfin, .of_basis b, by rw [finrank_eq_card_basis b, Fintype.card_fin], key⟩

end FurtherNotions.GilmerMasbaum

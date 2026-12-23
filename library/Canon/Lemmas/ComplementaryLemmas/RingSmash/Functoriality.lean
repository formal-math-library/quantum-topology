import Canon.Lemmas.ComplementaryLemmas.OrthogonalSmash.MonoidRing
import Canon.Lemmas.ComplementaryLemmas.RingSmash.Homotopy

/-!
# Functoriality of the smash product of ring spectra

A map `f : Y → Y'` of ring spectra gives the map `E ∧ f : E ∧ Y → E ∧ Y'`.

## Main definitions

* `ComplementaryLemmas.RingSmashProduct.map`: this map.
-/

open CategoryTheory DirectSum FurtherTheory FurtherNotions
open ComplementaryLemmas.OrthogonalSmash (ringHom_ext)

noncomputable section

namespace ComplementaryLemmas

variable {E Y Y' : OrthogonalRing}

theorem homotopyRingHom_comp {A B C : OrthogonalRing} (φ : A ⟶ B) (ψ : B ⟶ C)
    (x : ⨁ k, HomotopyPiece A k) :
    homotopyRingHom (φ ≫ ψ) x = homotopyRingHom ψ (homotopyRingHom φ x) := by
  rw [homotopyRingHom_apply, homotopyRingHom_apply, homotopyRingHom_apply]
  exact homotopySumMap_comp φ.toHom ψ.toHom x

namespace RingSmashProduct

/-- The map `E ∧ f : E ∧ Y → E ∧ Y'` of a map `f : Y → Y'` of ring spectra. -/
def map (P : RingSmashProduct E Y) (P' : RingSmashProduct E Y') (f : Y ⟶ Y') : P.ring ⟶ P'.ring :=
  P.lift P'.convenient (f := P'.inl) (g := f ≫ P'.inr)
    fun n m k h h' x y => P'.commuting n m k h h' x (f.f m y)

theorem map_mul (P : RingSmashProduct E Y) (P' : RingSmashProduct E Y') (f : Y ⟶ Y') (n m k : ℕ)
    (h : n + m = k) (x : E.X n) (y : Y.X m) :
    (P.map P' f).f k (P.ring.μ n m k h (P.inl.f n x) (P.inr.f m y)) =
      P'.ring.μ n m k h (P'.inl.f n x) (P'.inr.f m (f.f m y)) :=
  P.lift_mul _ _ n m k h x y

theorem inl_comp_map (P : RingSmashProduct E Y) (P' : RingSmashProduct E Y') (f : Y ⟶ Y') :
    P.inl ≫ P.map P' f = P'.inl := by
  refine ringHom_ext fun n x => ?_
  have := P.map_mul P' f n 0 n rfl x Y.ι
  rwa [P.inr.f_ι, (P.ring.μ_unit n _).2, f.f_ι, P'.inr.f_ι, (P'.ring.μ_unit n _).2] at this

theorem map_comp_fold (P : RingSmashProduct E Y) (Q : RingSmashProduct E E)
    (hE : HasConvenientLevels E.toMatrixGroupSpectrum) (f : Y ⟶ E) :
    (P.map Q f).toHom ≫ Q.fold hE (𝟙 E) = P.fold hE f :=
  (P.universal _ hE (productPairing (𝟙 E) f)).unique
    (fun n m k h x y => (congrArg ((Q.fold hE (𝟙 E)).f k) (P.map_mul Q f n m k h x y)).trans
      (Q.fold_mul hE (𝟙 E) n m k h x _)) (P.fold_mul hE f)

theorem inl_comp_fold (P : RingSmashProduct E Y)
    (hE : HasConvenientLevels E.toMatrixGroupSpectrum) (f : Y ⟶ E) :
    P.inl.toHom ≫ P.fold hE f = 𝟙 _ := by
  refine OrthogonalSpectrum.hom_ext (funext fun n => funext fun x => ?_)
  have := P.fold_mul hE f n 0 n rfl x Y.ι
  rwa [P.inr.f_ι, (P.ring.μ_unit n _).2, f.f_ι, (E.μ_unit n _).2] at this

end RingSmashProduct

end ComplementaryLemmas

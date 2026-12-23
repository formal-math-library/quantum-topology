import Canon.ClassicalLanglands.Pinning
import Mathlib.LinearAlgebra.RootSystem.Reduced

/-!
# Pinned reductive groups and based root data

The classification of pinned connected reductive groups over an algebraically closed field of
characteristic zero by their based root data, and the dual pinned group.
-/

universe u

open HopfAlgebra

/-- Over an algebraically closed field of characteristic zero, in any universe: every based root
datum is that of a pinned connected reductive group; an isomorphism between the based root data
of two such groups is induced by exactly one isomorphism of the pinned groups; every connected
reductive group has a pinning, and every pinned one has a based root datum, unique up to
re-indexing; and every pinned group has a dual pinned group, unique up to a unique isomorphism
that respects the pinnings and is the identity on characters of the dual torus.

Catalogue: qt-thm-w-gl-pinned-reductive-groups-from-based-root-data
First proved or stated (we believe): Chevalley (1958), Classification des groupes algébriques semi-simples (Séminaire Chevalley); Demazure (1965). -/
theorem pinnedReductiveGroups_basedRootDatum (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    (∀ (ι X Y : Type u) [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Free ℤ X]
        [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y] (R : RootDatum ι X Y),
      R.IsReduced → ∀ b : R.Base, ∃ (H : Type u) (_ : CommRing H) (_ : HopfAlgebra k H),
        IsReductive k H ∧ ConnectedSpace (PrimeSpectrum H) ∧
          ∃ P : Pinning k H X, P.HasBasedRootDatum R b) ∧
    (∀ (H H' : Type u) [CommRing H] [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H'],
      IsReductive k H → ConnectedSpace (PrimeSpectrum H) →
      IsReductive k H' → ConnectedSpace (PrimeSpectrum H') →
      ∀ (ι ι' X X' Y Y' : Type u) [Finite ι] [Finite ι'] [AddCommGroup X] [AddCommGroup X']
        [AddCommGroup Y] [AddCommGroup Y'] [Module.Free ℤ X] [Module.Finite ℤ X]
        [Module.Free ℤ X'] [Module.Finite ℤ X'] (P : Pinning k H X) (P' : Pinning k H' X')
        (R : RootDatum ι X Y) (R' : RootDatum ι' X' Y') (b : R.Base) (b' : R'.Base),
      R.IsReduced → R'.IsReduced → P.HasBasedRootDatum R b → P'.HasBasedRootDatum R' b' →
      ∀ e : RootPairing.Equiv R' R, (∀ i, e.indexEquiv i ∈ b.support ↔ i ∈ b'.support) →
        ∃! φ : H' ≃ₐc[k] H, P.IsMappedBy P' φ (RootPairing.Equiv.weightEquiv R' R e)) ∧
    (∀ (H : Type u) [CommRing H] [HopfAlgebra k H],
      IsReductive k H → ConnectedSpace (PrimeSpectrum H) →
        ∃ (X : Type u) (_ : AddCommGroup X) (_ : Module.Free ℤ X) (_ : Module.Finite ℤ X),
          Nonempty (Pinning k H X)) ∧
    (∀ (H X : Type u) [CommRing H] [HopfAlgebra k H] [AddCommGroup X] [Module.Free ℤ X]
        [Module.Finite ℤ X] (P : Pinning k H X),
      IsReductive k H → ConnectedSpace (PrimeSpectrum H) →
        (∃ (ι : Type u) (_ : Finite ι) (R : RootDatum ι X (Module.Dual ℤ X)) (b : R.Base),
          (∀ x l, R.toLinearMap x l = l x) ∧ R.IsReduced ∧ P.HasBasedRootDatum R b) ∧
        (∀ (ι ι' Y Y' : Type u) [Finite ι] [Finite ι'] [AddCommGroup Y] [AddCommGroup Y']
            (R : RootDatum ι X Y) (R' : RootDatum ι' X Y') (b : R.Base) (b' : R'.Base),
          P.HasBasedRootDatum R b → P.HasBasedRootDatum R' b' →
            ∃ e : RootPairing.Equiv R R', (∀ x, e.weightMap x = x) ∧
              ∀ i, e.indexEquiv i ∈ b'.support ↔ i ∈ b.support) ∧
        (∃ (Hd : Type u) (_ : CommRing Hd) (_ : HopfAlgebra k Hd),
          IsReductive k Hd ∧ ConnectedSpace (PrimeSpectrum Hd) ∧
          ∃ Pd : Pinning k Hd (Module.Dual ℤ X), P.IsDual Pd ∧
            ∀ (Hd' : Type u) [CommRing Hd'] [HopfAlgebra k Hd']
              (Pd' : Pinning k Hd' (Module.Dual ℤ X)),
              IsReductive k Hd' → ConnectedSpace (PrimeSpectrum Hd') → P.IsDual Pd' →
                ∃! φ : Hd' ≃ₐc[k] Hd, Pd.IsMappedBy Pd' φ (LinearEquiv.refl ℤ _))) := sorry

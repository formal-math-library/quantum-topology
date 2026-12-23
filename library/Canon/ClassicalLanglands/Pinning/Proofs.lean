/-
Pinned reductive groups and based root data: proof.
-/
import Canon.ClassicalLanglands.Pinning.Statements
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Isomorphism.Pinning
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.DualPinning
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.ExistsPinning
import Canon.Lemmas.RootDatum.RepresentativeAlgebra.Pinning

/-!
# Pinned reductive groups and based root data: proof

The maximal torus of a pinning has a root decomposition, so the existence and isomorphism
theorems for root decompositions give the classification, and with it the dual pinned group.
-/

universe u

open HopfAlgebra

namespace HopfAlgebra.Pinning

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

/-- The maximal torus of a pinning of a connected reductive group has a root decomposition. -/
theorem exists_rootDecomposition_torus [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
    (P : Pinning k H X) :
    ∃ (ι : Type u) (_ : Finite ι) (R : RootDatum ι X (Module.Dual ℤ X)),
      (∀ x l, R.toLinearMap x l = l x) ∧ R.IsReduced ∧ Nonempty (RootDecomposition P.torus R) := by
  have := hH.1
  exact hH.exists_rootDecomposition P.torus_surjective fun ξ hξ ↦
    hH.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus hξ

end HopfAlgebra.Pinning

/-- Based root data classify pinned connected reductive groups in characteristic zero, and a
pinned group has a dual one.

Route: the classical classification, through the Lie algebra. Existence:
`RootPairing.Base.exists_pinning`, for the group whose functions are the matrix coefficients of the
weighted representations of the based root datum. Isomorphism theorem:
`HopfAlgebra.Pinning.existsUnique_isMappedBy`, from the triangular frames of the two pinnings.
Structure theory: `HopfAlgebra.IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero` (the Lie
algebra of a maximal torus is its own centraliser),
`HopfAlgebra.IsReductive.exists_rootDecomposition` (the root datum),
`HopfAlgebra.RootDecomposition.exists_hasBasedRootDatum` (the base of a Borel subgroup),
`HopfAlgebra.IsReductive.exists_pinning`, `HopfAlgebra.BorelTorus.HasBasedRootDatum.exists_equiv`.
Dual group: `HopfAlgebra.Pinning.exists_isDual`, the first two parts applied to the flipped based
root datum. Departures: no Steinberg presentation, big cell or integral forms; the group of a based
root datum is built from representations of its Lie algebra, and morphisms are determined by their
maps of Lie algebras, which is particular to characteristic zero. -/
theorem pinnedReductiveGroups_basedRootDatum_proved (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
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
                ∃! φ : Hd' ≃ₐc[k] Hd, Pd.IsMappedBy Pd' φ (LinearEquiv.refl ℤ _))) := by
  have hex : ∀ (ι X Y : Type u) [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Free ℤ X]
      [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y] (R : RootDatum ι X Y),
      R.IsReduced → ∀ b : R.Base, ∃ (H : Type u) (_ : CommRing H) (_ : HopfAlgebra k H),
        IsReductive k H ∧ ConnectedSpace (PrimeSpectrum H) ∧
          ∃ P : Pinning k H X, P.HasBasedRootDatum R b :=
    fun _ _ _ _ _ _ _ _ _ _ R _ b => RootPairing.Base.exists_pinning (P := R) k b
  have hiso : ∀ (H H' : Type u) [CommRing H] [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H'],
      IsReductive k H → ConnectedSpace (PrimeSpectrum H) →
      IsReductive k H' → ConnectedSpace (PrimeSpectrum H') →
      ∀ (ι ι' X X' Y Y' : Type u) [Finite ι] [Finite ι'] [AddCommGroup X] [AddCommGroup X']
        [AddCommGroup Y] [AddCommGroup Y'] [Module.Free ℤ X] [Module.Finite ℤ X]
        [Module.Free ℤ X'] [Module.Finite ℤ X'] (P : Pinning k H X) (P' : Pinning k H' X')
        (R : RootDatum ι X Y) (R' : RootDatum ι' X' Y') (b : R.Base) (b' : R'.Base),
      R.IsReduced → R'.IsReduced → P.HasBasedRootDatum R b → P'.HasBasedRootDatum R' b' →
      ∀ e : RootPairing.Equiv R' R, (∀ i, e.indexEquiv i ∈ b.support ↔ i ∈ b'.support) →
        ∃! φ : H' ≃ₐc[k] H, P.IsMappedBy P' φ (RootPairing.Equiv.weightEquiv R' R e) := by
    intro H H' _ _ _ _ hH hc hH' hc' ι ι' X X' Y Y' _ _ _ _ _ _ _ _ _ _ P P' R R' b b' _ _
      hb hb' e he
    have := hH.1
    have := hH'.1
    obtain ⟨ι₀, _, R₀, -, _, ⟨F₀⟩⟩ := P.exists_rootDecomposition_torus hH
    obtain ⟨ι₀', _, R₀', -, _, ⟨F₀'⟩⟩ := P'.exists_rootDecomposition_torus hH'
    exact Pinning.existsUnique_isMappedBy hH hH' P P' hb hb' F₀ F₀' e he
  refine ⟨hex, hiso, fun H _ _ hH hc => hH.exists_pinning, ?_⟩
  intro H X _ _ _ _ _ P hH hc
  have := hH.1
  obtain ⟨ι, _, R, hev, hred, ⟨F⟩⟩ := P.exists_rootDecomposition_torus hH
  obtain ⟨b, -, hb⟩ := F.exists_hasBasedRootDatum (P := P.toBorelTorus)
  refine ⟨⟨ι, ‹_›, R, b, hev, hred, hb⟩,
    fun ι₁ ι₂ Y₁ Y₂ _ _ _ _ R₁ R₂ b₁ b₂ h₁ h₂ => h₁.exists_equiv h₂,
    P.exists_isDual (fun ι' _ R' h b' => hex ι' _ _ R' h b') ?_ R b hev hred hb⟩
  intro Hd Hd' _ _ _ _ hd hc₁ hd' hc₂ ι₁ ι₂ _ _ Pd Pd' R₁ R₂ b₁ b₂
  exact hiso Hd Hd' hd hc₁ hd' hc₂ ι₁ ι₂ _ _ _ _ Pd Pd' R₁ R₂ b₁ b₂

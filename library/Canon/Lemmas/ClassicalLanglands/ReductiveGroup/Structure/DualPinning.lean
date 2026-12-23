/-
The dual pinned group from existence and the isomorphism theorem.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.BasedRootDatum

/-!
# The dual pinned group

If every based root datum on the cocharacters of the torus of a pinned group is that of a pinned
connected reductive group, and isomorphisms of based root data are induced by unique isomorphisms
of pinned groups, then a pinned group with a based root datum has a dual pinned group, unique up
to a unique isomorphism that is the identity on the characters of the dual torus.

## Main results

* `HopfAlgebra.Pinning.exists_isDual`: existence and uniqueness of the dual pinned group.
-/

noncomputable section

universe u

namespace HopfAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X]

/-- A pinned group with a based root datum has a dual pinned group, unique up to a unique
isomorphism respecting the pinnings and the characters, provided based root data on its
cocharacters are realised (`hex`) and their isomorphisms are induced uniquely (`hiso`). -/
theorem Pinning.exists_isDual (P : Pinning k H X)
    (hex : ∀ (ι : Type u) [Finite ι] (R : RootDatum ι (Module.Dual ℤ X) X), R.IsReduced →
      ∀ b : R.Base, ∃ (Hd : Type u) (_ : CommRing Hd) (_ : HopfAlgebra k Hd),
        IsReductive k Hd ∧ ConnectedSpace (PrimeSpectrum Hd) ∧
          ∃ Pd : Pinning k Hd (Module.Dual ℤ X), Pd.HasBasedRootDatum R b)
    (hiso : ∀ (Hd Hd' : Type u) [CommRing Hd] [HopfAlgebra k Hd] [CommRing Hd']
      [HopfAlgebra k Hd'], IsReductive k Hd → ConnectedSpace (PrimeSpectrum Hd) →
      IsReductive k Hd' → ConnectedSpace (PrimeSpectrum Hd') →
      ∀ (ι ι' : Type u) [Finite ι] [Finite ι'] (Pd : Pinning k Hd (Module.Dual ℤ X))
        (Pd' : Pinning k Hd' (Module.Dual ℤ X)) (R : RootDatum ι (Module.Dual ℤ X) X)
        (R' : RootDatum ι' (Module.Dual ℤ X) X) (b : R.Base) (b' : R'.Base),
      R.IsReduced → R'.IsReduced → Pd.HasBasedRootDatum R b → Pd'.HasBasedRootDatum R' b' →
      ∀ e : RootPairing.Equiv R' R, (∀ i, e.indexEquiv i ∈ b.support ↔ i ∈ b'.support) →
        ∃! φ : Hd' ≃ₐc[k] Hd, Pd.IsMappedBy Pd' φ (RootPairing.Equiv.weightEquiv R' R e))
    {ι : Type u} [Finite ι] (R : RootDatum ι X (Module.Dual ℤ X)) (b : R.Base)
    (hev : ∀ x l, R.toLinearMap x l = l x) (hred : R.IsReduced)
    (hR : P.HasBasedRootDatum R b) :
    ∃ (Hd : Type u) (_ : CommRing Hd) (_ : HopfAlgebra k Hd),
      IsReductive k Hd ∧ ConnectedSpace (PrimeSpectrum Hd) ∧
      ∃ Pd : Pinning k Hd (Module.Dual ℤ X), P.IsDual Pd ∧
        ∀ (Hd' : Type u) [CommRing Hd'] [HopfAlgebra k Hd']
          (Pd' : Pinning k Hd' (Module.Dual ℤ X)),
          IsReductive k Hd' → ConnectedSpace (PrimeSpectrum Hd') → P.IsDual Pd' →
            ∃! φ : Hd' ≃ₐc[k] Hd, Pd.IsMappedBy Pd' φ (LinearEquiv.refl ℤ _) := by
  obtain ⟨Hd, _, _, hd, hc, Pd, hPd⟩ := hex ι R.flip inferInstance b.flip
  have hdual : P.IsDual Pd := ⟨ι, ‹_›, R, b, hev, hR, hPd⟩
  refine ⟨Hd, ‹_›, ‹_›, hd, hc, Pd, hdual, fun Hd' _ _ Pd' hd' hc' hdual' => ?_⟩
  obtain ⟨ι₁, ι₂, _, _, R₁, R₂, b₁, b₂, e, h₁, h₂, hd₁, hd₂, hw, hb⟩ :=
    hdual.exists_equiv hdual'
  have hred₁ : R₁.IsReduced := hR.isReduced h₁ hred
  have hred₂ : R₂.IsReduced := hR.isReduced h₂ hred
  have hf : RootPairing.Equiv.weightEquiv R₂.flip R₁.flip e = LinearEquiv.refl ℤ _ :=
    LinearEquiv.ext hw
  exact hf ▸ hiso Hd Hd' hd hc hd' hc' ι₁ ι₂ Pd Pd' R₁.flip R₂.flip b₁.flip b₂.flip
    inferInstance inferInstance hd₁ hd₂ e hb

end HopfAlgebra

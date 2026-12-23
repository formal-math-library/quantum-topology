import Canon.AlgebraicGeometry.Spectral.FiniteFlat
import Canon.AlgebraicGeometry.Spectral.CartierDuality
import Canon.AlgebraicGeometry.Sites.Fpqc
import Canon.AlgebraicTopology.Spectrum.EInfinityRing.Units
import Canon.AlgebraicTopology.Chromatic.EilenbergMacLaneSpaces
import Canon.AlgebraicTopology.Chromatic.SpectralCartierDuality
import Canon.AlgebraicTopology.Quasicategory.Operad.Monoidal
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

universe u w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial

namespace DerivedCategory

variable [HasDerivedCategory.{w} AddCommGrpCat.{0}]

/-- A ℤ-module spectrum `M` is `p`-nilpotent: `M[p⁻¹] ≃ 0`, i.e. `(π_m M)[p⁻¹] = 0` for all `m`.
See more: hopkins-lurie-ambidexterity, Construction 5.3.37.
See more: lurie-ec1, Warning 6.5.10.
Catalogue: ht-def-p-nilpotent-z-module-spectrum. -/
def IsPNilpotent (p : ℕ) (M : DerivedCategory AddCommGrpCat.{0}) : Prop :=
  ∀ m : ℤ, Subsingleton
    (LocalizedModule (Submonoid.powers (p : ℤ)) ((homologyFunctor AddCommGrpCat.{0} m).obj M))

/-- `Mod_ℤ^{p-nil}`: the full subcategory of `Mod_ℤ` on the `p`-nilpotent ℤ-module spectra.
See more: hopkins-lurie-ambidexterity, Construction 5.3.37.
See more: lurie-ec1, Warning 6.5.10.
Catalogue: ht-def-p-nilpotent-z-module-spectrum. -/
abbrev PNilpotent (p : ℕ) : Type _ := ObjectProperty.FullSubcategory (IsPNilpotent.{w} p)

/-- The inclusion `Mod_ℤ^{p-fin} ⊆ Mod_ℤ^{p-nil}`: `π_m M` of order `p^k` is killed by `p^k`.
See more: hopkins-lurie-ambidexterity, Construction 5.3.37.
Catalogue: ht-def-p-nilpotent-z-module-spectrum. -/
noncomputable def pFiniteToPNilpotent (p : ℕ) : PFinite.{w} p ⥤ PNilpotent.{w} p :=
  ObjectProperty.ιOfLE fun M hM m ↦ by
    obtain ⟨hfin, k, hk⟩ := hM.1 (-m)
    rw [neg_neg] at hfin hk
    rw [LocalizedModule.subsingleton_iff]
    exact fun x ↦ ⟨(p : ℤ) ^ k, ⟨k, rfl⟩, by
      rw [← Nat.cast_pow, ← hk, natCast_zsmul, card_nsmul_eq_zero']⟩

/-- `(M, N) ↦ M ⊗_ℤ N` on `Mod_ℤ^{p-fin} × Mod_ℤ^{p-fin}`, for a tensor bifunctor `T` on `Mod_ℤ`.
See more: hopkins-lurie-ambidexterity, Notation 5.3.38.
Catalogue: ht-con-the-category-vpair-of-pairings-of-p-finite-z-module-spectra. -/
noncomputable def pFiniteTensor
    (T : DerivedCategory AddCommGrpCat.{0} ⥤ DerivedCategory AddCommGrpCat.{0} ⥤
      DerivedCategory AddCommGrpCat.{0}) (p : ℕ) : PFinite.{w} p × PFinite.{w} p ⥤
      DerivedCategory AddCommGrpCat.{0} :=
  (ObjectProperty.ι _).prod (ObjectProperty.ι _) ⋙ Functor.uncurry.obj T

/-- `Σⁿℚ_p/ℤ_p`, the target of the pairings of `VPair` (`π_n = H^{-n} = ℚ_p/ℤ_p`).
See more: hopkins-lurie-ambidexterity, Notation 5.3.38.
Catalogue: ht-con-the-category-vpair-of-pairings-of-p-finite-z-module-spectra. -/
noncomputable abbrev suspQuotPadicInt (p : ℕ) [Fact p.Prime] (n : ℕ) :
    DerivedCategory AddCommGrpCat.{0} :=
  eilenbergMacLane.{w} (AddCommGrpCat.of (Padic.QuotPadicInt p)) n

/-- `VPair = (Mod^{p-fin}_ℤ × Mod^{p-fin}_ℤ) ×_{Mod_ℤ} (Mod_ℤ)_{/Σⁿℚ_p/ℤ_p}`: triples `(M, N, α)`,
`α : M ⊗_ℤ N → Σⁿℚ_p/ℤ_p`; maps `(f, g)` with `α' ∘ (f ⊗ g) = α`.
See more: hopkins-lurie-ambidexterity, Notation 5.3.38.
Catalogue: ht-con-the-category-vpair-of-pairings-of-p-finite-z-module-spectra. -/
abbrev PFinitePairings (T : DerivedCategory AddCommGrpCat.{0} ⥤ DerivedCategory AddCommGrpCat.{0} ⥤
    DerivedCategory AddCommGrpCat.{0}) (p : ℕ) [Fact p.Prime] (n : ℕ) : Type _ :=
  CostructuredArrow (pFiniteTensor.{w} T p) (suspQuotPadicInt.{w} p n)

end DerivedCategory

namespace AlgebraicGeometry.Spectral.AlgebrasOver

open ComplementaryLemmas.CartierDuality

variable (C : AlgebrasOver.{u})

/-- The pointwise smash product `(G, H) ↦ G ⊗ H` on the homotopy category of `Fun(CAlg_E, Spcn)`,
with the functors of two finite pointed sets as values (see `AlgebrasOver.smash`).
See more: hopkins-lurie-ambidexterity, Notation 5.3.38.
Catalogue: ht-con-the-category-wpair-of-pairings-of-finite-flat-group-schemes. -/
noncomputable def hoTensor : ((SSet.truncation 2).obj C.functors).HomotopyCategory ×
    ((SSet.truncation 2).obj C.functors).HomotopyCategory ⥤
      ((SSet.truncation 2).obj (biFunctors C)).HomotopyCategory :=
  SSet.Truncated.HomotopyCategory.BinaryProduct.inverse _ _ ⋙
    SSet.Truncated.mapHomotopyCategory ((SSet.truncation 2).map C.tensor)

/-- `hFF_E`: the objects of `hFun(CAlg_E, Spcn)` equivalent to a finite flat group scheme.
See more: hopkins-lurie-ambidexterity, Notation 5.3.38.
Catalogue: ht-con-the-category-wpair-of-pairings-of-finite-flat-group-schemes. -/
def hoFiniteFlatGroupSchemes :
    ObjectProperty ((SSet.truncation 2).obj C.functors).HomotopyCategory :=
  fun X ↦ ∃ G, C.IsFiniteFlatGroupScheme G ∧ Nonempty (X ≅ SSet.hoObj G)

/-- `(G, H) ↦ G ⊗ H` on `hFF_E × hFF_E`.
See more: hopkins-lurie-ambidexterity, Notation 5.3.38.
Catalogue: ht-con-the-category-wpair-of-pairings-of-finite-flat-group-schemes. -/
noncomputable def finiteFlatTensor : C.hoFiniteFlatGroupSchemes.FullSubcategory ×
    C.hoFiniteFlatGroupSchemes.FullSubcategory ⥤
      ((SSet.truncation 2).obj (biFunctors C)).HomotopyCategory :=
  (ObjectProperty.ι _).prod (ObjectProperty.ι _) ⋙ C.hoTensor

/-- The slice over `GL₁` that the pairings `G ⊗ H → GL₁` lie in: the relative overcategory
(HA 2.2.2.1) over `S = Δ⁰` of the functor `⟨m⟩, ⟨n⟩ ↦ GL₁(⟨m⟩ ∧ ⟨n⟩)`.
See more: hopkins-lurie-ambidexterity, Notation 5.3.38.
Catalogue: ht-con-the-category-wpair-of-pairings-of-finite-flat-group-schemes. -/
noncomputable abbrev unitsSlice : SSet.{u + 1} :=
  SSet.relativeOverSlice (K := Δ[0]) (SSet.stdSimplex.isTerminalObj₀.from (biFunctors C))
    (SSet.const ((onSmash C).app _ C.units))

/-- The projection `(X → GL₁) ↦ X` of `unitsSlice`: evaluation at the cone point of `Δ⁰ ⋆ Δ⁰`.
See more: hopkins-lurie-ambidexterity, Notation 5.3.38.
Catalogue: ht-con-the-category-wpair-of-pairings-of-finite-flat-group-schemes. -/
noncomputable def unitsSliceSource : C.unitsSlice ⟶ biFunctors C :=
  (pullback.fst _ _ : C.unitsSlice ⟶ _) ≫
    lift (SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.leftConePoint.app Δ[0]) (𝟙 _) ≫
      (ihom.ev _).app (biFunctors C)

/-- `(G, H) ↦ G ⊗ H` on `FF_E × FF_E`, the restriction of the pointwise smash product.
See more: hopkins-lurie-ambidexterity, Notation 5.3.38.
Catalogue: ht-con-the-category-wpair-of-pairings-of-finite-flat-group-schemes. -/
noncomputable def finiteFlatTensorMap :
    (C.finiteFlatGroupSchemes : SSet.{u + 1}) ⊗ (C.finiteFlatGroupSchemes : SSet.{u + 1}) ⟶
      biFunctors C :=
  (C.finiteFlatGroupSchemes.ι ⊗ₘ C.finiteFlatGroupSchemes.ι) ≫ C.tensor

/-- `WPair = (FF_E × FF_E) ×_{Fun(CAlg_E, Spcn)} Fun(CAlg_E, Spcn)_{/GL₁}`, a pullback of simplicial
sets: its vertices are triples `(G, H, β)` with `β : G ⊗ H → GL₁`. Maps out of a smash product are
read as bilinear maps, so the pullback is formed over the functors of two finite pointed sets.
See more: hopkins-lurie-ambidexterity, Notation 5.3.38.
Catalogue: ht-con-the-category-wpair-of-pairings-of-finite-flat-group-schemes. -/
noncomputable abbrev finiteFlatPairings : SSet.{u + 1} :=
  pullback C.finiteFlatTensorMap C.unitsSliceSource

/-- The homotopy-category shadow of `WPair`: triples `(G, H, [β])`, `[β] : G ⊗ H → GL₁` in
`hFun(CAlg_E, Spcn)`; maps `(f, g)` with `[β'] ∘ (f ⊗ g) = [β]` (the homotopy is forgotten).
See more: hopkins-lurie-ambidexterity, Notation 5.3.38.
Catalogue: ht-con-the-category-wpair-of-pairings-of-finite-flat-group-schemes. -/
abbrev HoFiniteFlatPairings : Type _ :=
  CostructuredArrow C.finiteFlatTensor ((SSet.Truncated.mapHomotopyCategory
    ((SSet.truncation 2).map (onSmash C))).obj (SSet.hoObj C.units))

end AlgebraicGeometry.Spectral.AlgebrasOver

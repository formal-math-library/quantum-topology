import Canon.AlgebraicTopology.Chromatic.Localization
import Canon.AlgebraicTopology.ComplexOriented.MoravaKTheory
import Canon.AlgebraicTopology.Spectrum.Symmetric.Ring

universe u

open CategoryTheory Limits MvPolynomial

namespace SSet.SymmetricSpectrum.DerivedSmashData

variable {D : Type*} [Category* D] {L : SSet.SymmetricSpectrum.{u} ⥤ D}
  [L.IsLocalization stableEquivalences] (T : DerivedSmashData L)

/-- `E`-acyclicity is invariant under isomorphism of `E` in `Sp_sS`: if `E ≅ E'` then
`E`-acyclic and `E'`-acyclic spectra coincide. -/
theorem isAcyclic_eq_of_iso {E E' : SSet.SymmetricSpectrum.{u}} (e : E ≅ E') :
    T.isAcyclic E = T.isAcyclic E' := by
  funext X
  exact propext ⟨fun ⟨i⟩ => ⟨((T.smash.mapIso (L.mapIso e)).app (L.obj X)).symm ≪≫ i⟩,
    fun ⟨i⟩ => ⟨(T.smash.mapIso (L.mapIso e)).app (L.obj X) ≪≫ i⟩⟩

/-- E-acyclicity depends only on `γE`: an isomorphism `γE ≅ γE'` in `SHC` suffices. -/
theorem isAcyclic_eq_of_iso_obj {E E' : SSet.SymmetricSpectrum.{u}} (e : L.obj E ≅ L.obj E') :
    T.isAcyclic E = T.isAcyclic E' := by
  funext X
  exact propext ⟨fun ⟨i⟩ => ⟨((T.smash.mapIso e).app (L.obj X)).symm ≪≫ i⟩,
    fun ⟨i⟩ => ⟨(T.smash.mapIso e).app (L.obj X) ≪≫ i⟩⟩

/-- The trivial spectrum is E-acyclic for every `E`. -/
theorem chromatic_isAcyclic_trivial (E : SSet.SymmetricSpectrum.{u}) :
    T.isAcyclic E trivial.{u} :=
  ⟨(T.braiding.app (L.obj E)).app (L.obj trivial.{u}) ≪≫ T.trivialSmash (L.obj E)⟩

/-- Degenerate case: the trivial spectrum has type `∞`.
Catalogue: ht-def-type-of-a-spectrum-complex. -/
theorem chromaticType_trivial (K : ℕ → SSet.SymmetricSpectrum.{u}) :
    T.chromaticType K trivial.{u} = ⊤ := by
  unfold chromaticType
  simp only [iInf_eq_top]
  intro m h
  exact absurd (T.chromatic_isAcyclic_trivial (K m)) h

/-- Characterisation: a spectrum with `K(0)_* X ≠ 0` (rationally nontrivial) has type `0`.
Catalogue: ht-def-type-of-a-spectrum-complex. -/
theorem chromaticType_eq_zero (K : ℕ → SSet.SymmetricSpectrum.{u})
    (X : SSet.SymmetricSpectrum.{u}) (h : ¬ T.isAcyclic (K 0) X) : T.chromaticType K X = 0 :=
  nonpos_iff_eq_zero.mp ((iInf₂_le 0 h).trans_eq Nat.cast_zero)

/-- Characterisation: if `K(m)_* X = 0` for `m < n` and `K(n)_* X ≠ 0`, then `X` has type `n`.
Catalogue: ht-def-type-of-a-spectrum-complex. -/
theorem chromaticType_eq_of (K : ℕ → SSet.SymmetricSpectrum.{u}) (X : SSet.SymmetricSpectrum.{u})
    (n : ℕ) (hlt : ∀ m < n, T.isAcyclic (K m) X) (hn : ¬ T.isAcyclic (K n) X) :
    T.chromaticType K X = n :=
  le_antisymm (iInf₂_le n hn) (le_iInf₂ fun m hm => by
    exact_mod_cast (not_lt.mp fun hlt' => hm (hlt m hlt')))

/-- For the constant family `K m = 𝕊`, the sphere spectrum has type `0` (not the empty
infimum `⊤`, nor the supremum `⊤` of the ⸢largest `m`⸣ reading), granted `γ𝕊 ≇ γ(∗)`.
Catalogue: ht-def-type-of-a-spectrum-complex. -/
theorem chromaticType_sphere (h : ¬ Nonempty (L.obj sphereSpectrum.{u} ≅ L.obj trivial.{u})) :
    T.chromaticType (fun _ => sphereSpectrum.{u}) sphereSpectrum.{u} = 0 :=
  T.chromaticType_eq_zero _ _ fun ⟨i⟩ =>
    h ⟨(T.leftUnitor.app (L.obj sphereSpectrum.{u})).symm ≪≫ i⟩

variable [HasZeroMorphisms D]

/-- E-localizations depend only on the isomorphism class of `E` in `Sp_sS`. -/
theorem isBousfieldLocalization_congr {E E' : SSet.SymmetricSpectrum.{u}} (e : E ≅ E') {X Y : D}
    (a : X ⟶ Y) : T.IsBousfieldLocalization E a ↔ T.IsBousfieldLocalization E' a := by
  have h : T.isLocal E = T.isLocal E' := by
    show ((T.isAcyclic E).map L).rightOrthogonal = ((T.isAcyclic E').map L).rightOrthogonal
    rw [T.isAcyclic_eq_of_iso e]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(congrFun h Y).mp h1, fun Z hZ g => h2 ((congrFun h Z).mpr hZ) g⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(congrFun h Y).mpr h1, fun Z hZ g => h2 ((congrFun h Z).mp hZ) g⟩

/-- E-locality depends only on `γE`: an isomorphism `γE ≅ γE'` in `SHC` suffices. -/
theorem isLocal_eq_of_iso_obj {E E' : SSet.SymmetricSpectrum.{u}} (e : L.obj E ≅ L.obj E') :
    T.isLocal E = T.isLocal E' := by
  show ((T.isAcyclic E).map L).rightOrthogonal = ((T.isAcyclic E').map L).rightOrthogonal
  rw [T.isAcyclic_eq_of_iso_obj e]

/-- E-localizations depend only on `γE`: the variant of `isBousfieldLocalization_congr`
for an isomorphism `γE ≅ γE'` in `SHC` (acyclicity depends only on `γE`). -/
theorem isBousfieldLocalization_congr_of_iso {E E' : SSet.SymmetricSpectrum.{u}}
    (e : L.obj E ≅ L.obj E') {X Y : D} (a : X ⟶ Y) :
    T.IsBousfieldLocalization E a ↔ T.IsBousfieldLocalization E' a := by
  have h := T.isLocal_eq_of_iso_obj e
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(congrFun h Y).mp h1, fun Z hZ g => h2 ((congrFun h Z).mpr hZ) g⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(congrFun h Y).mpr h1, fun Z hZ g => h2 ((congrFun h Z).mp hZ) g⟩

/-- The `∗`-local objects are the zero objects of `SHC`. -/
theorem chromatic_isLocal_trivial_iff (Y : D) : T.isLocal trivial.{u} Y ↔ IsZero Y := by
  constructor
  · intro h
    have := Localization.essSurj L stableEquivalences
    have he : (L.objObjPreimageIso Y).hom = 0 :=
      h _ ⟨L.objPreimage Y, ⟨T.trivialSmash _⟩, ⟨Iso.refl _⟩⟩
    refine (IsZero.iff_id_eq_zero Y).2 ?_
    rw [← (L.objObjPreimageIso Y).inv_hom_id, he, comp_zero]
  · intro hY X f _
    exact hY.eq_of_tgt _ _

section Chromatic

variable [HasFiniteCoproducts SSet.SymmetricSpectrum.{u}]

/-- Characterisation (easiest instance): `L_0` is Bousfield localization at `K(0)` alone (the
wedge `K(0) ∨ ⋯ ∨ K(n)` at `n = 0` has the single summand `K(0)`): rationalization for
`K(0) = HQ`.
Catalogue: ht-con-chromatic-localization. -/
theorem isChromaticLocalization_zero_iff (K : ℕ → SSet.SymmetricSpectrum.{u}) {X Y : D}
    (a : X ⟶ Y) : T.IsChromaticLocalization K 0 a ↔ T.IsBousfieldLocalization (K 0) a :=
  T.isBousfieldLocalization_congr (coproductUniqueIso fun i : Fin 1 => K i) a

/-- Characterisation: `L_n` depends only on `K(0), …, K(n)`, not on `K(n + 1)` or beyond.
Catalogue: ht-con-chromatic-localization. -/
theorem isChromaticLocalization_congr {K K' : ℕ → SSet.SymmetricSpectrum.{u}} (n : ℕ)
    (h : ∀ i ≤ n, K i = K' i) {X Y : D} (a : X ⟶ Y) :
    T.IsChromaticLocalization K n a ↔ T.IsChromaticLocalization K' n a :=
  T.isBousfieldLocalization_congr
    (Sigma.mapIso fun i : Fin (n + 1) => eqToIso (h i (Nat.lt_succ_iff.mp i.isLt))) a

/-- Characterisation (`L_0` is rationalization): for `K 0` with `γ(K 0) ≅ γ(HQ)`, `HQ` the
Eilenberg–MacLane spectrum of `ℚ`, `L_0` is Bousfield localization at `HQ`. `K` is an arbitrary
family, so `K 0 = HQ` is the hypothesis `hK`; without it the statement fails (`K 0 = ∗`).
Catalogue: ht-con-chromatic-localization. -/
theorem isChromaticLocalization_zero_iff_of_iso (K : ℕ → SSet.SymmetricSpectrum.{u})
    (hK : L.obj (K 0) ≅ L.obj (eilenbergMacLane (ULift.{u} ℚ))) {X Y : D} (a : X ⟶ Y) :
    T.IsChromaticLocalization K 0 a ↔
      T.IsBousfieldLocalization (eilenbergMacLane (ULift.{u} ℚ)) a :=
  (T.isChromaticLocalization_zero_iff K a).trans (T.isBousfieldLocalization_congr_of_iso hK a)

/-- Test (degenerate family): for `K i = ∗`, a map `a : X ⟶ Y` is an `L_0`-localization iff `Y`
is a zero object of `SHC`: it holds for `Y = 0` and fails for every nonzero `Y`.
Catalogue: ht-con-chromatic-localization. -/
theorem isChromaticLocalization_trivial_zero_iff {X Y : D} (a : X ⟶ Y) :
    T.IsChromaticLocalization (fun _ => trivial.{u}) 0 a ↔ IsZero Y := by
  rw [T.isChromaticLocalization_zero_iff]
  constructor
  · exact fun h => (T.chromatic_isLocal_trivial_iff Y).1 h.isLocal_target
  · intro hY
    refine ⟨(T.chromatic_isLocal_trivial_iff Y).2 hY, fun Z hZ g => ?_⟩
    exact ⟨0, ((T.chromatic_isLocal_trivial_iff Z).1 hZ).eq_of_tgt _ _,
      fun _ _ => hY.eq_of_src _ _⟩

end Chromatic

/-- Degenerate case: if `E(n) = ∗`, every object of `Sp_n` is a zero object of `SHC`.
Catalogue: ht-def-category-of-e-n-local-spectra-sp-n. -/
theorem isZero_of_chromaticLocalSpectra_trivial (E : ℕ → SSet.SymmetricSpectrum.{u}) (n : ℕ)
    (hE : E n = trivial.{u}) (X : T.ChromaticLocalSpectra E n) : IsZero X.obj := by
  have key : ∀ Y : D, T.isLocal (E n) Y → IsZero Y := by
    rw [hE]
    exact fun Y hY => (T.chromatic_isLocal_trivial_iff Y).1 hY
  exact key X.obj X.property

/-- Degenerate case: if `γ(∗)` is a zero object and `E(n) = 𝕊`, every object of `SHC` lies in
`Sp_n`.
Catalogue: ht-def-category-of-e-n-local-spectra-sp-n. -/
theorem exists_chromaticLocalSpectra_of_sphere (h0 : IsZero (L.obj trivial.{u}))
    (E : ℕ → SSet.SymmetricSpectrum.{u}) (n : ℕ) (hE : E n = sphereSpectrum.{u}) (Y : D) :
    ∃ Z : T.ChromaticLocalSpectra E n, Nonempty (Z.obj ≅ Y) := by
  have h : T.isLocal (E n) Y := by
    rw [hE]
    rintro X f ⟨A, ⟨e⟩, ⟨e'⟩⟩
    exact (h0.of_iso (e'.symm ≪≫ (T.leftUnitor.app (L.obj A)).symm ≪≫ e)).eq_of_src _ _
  exact ⟨⟨Y, h⟩, ⟨Iso.refl _⟩⟩

/-- Characterisation (`n = 0`, `Sp_0` is the `HQ`-local spectra): an object `Y` of `SHC` lies in
`Sp_0 = ChromaticLocalSpectra E 0` (`T.isLocal (E 0) Y`) iff `Y` is `HQ`-local, for `E 0` with
`γ(E 0) ≅ γ(HQ)`. `E` is an arbitrary family, so `E 0 = HQ` is the hypothesis `hE`.
Catalogue: ht-def-category-of-e-n-local-spectra-sp-n. -/
theorem chromaticLocalSpectra_zero_iff_of_iso (E : ℕ → SSet.SymmetricSpectrum.{u})
    (hE : L.obj (E 0) ≅ L.obj (eilenbergMacLane (ULift.{u} ℚ))) (Y : D) :
    T.isLocal (E 0) Y ↔ T.isLocal (eilenbergMacLane (ULift.{u} ℚ)) Y :=
  Iff.of_eq (congrFun (T.isLocal_eq_of_iso_obj hE) Y)

end SSet.SymmetricSpectrum.DerivedSmashData

namespace UnitarySpectrum

/-- A polynomial in no variables is the constant `coeff 0 φ`. -/
theorem eq_C_coeff_zero_of_fin_zero {R : Type*} [CommRing R] (φ : MvPolynomial (Fin 0) R) :
    φ = C (coeff 0 φ) := by
  ext d
  rw [show d = 0 from Finsupp.ext fun i => i.elim0, coeff_zero_C]

/-- In no variables, the weighted-homogeneous part of degree `0` is the base ring. -/
noncomputable def weightedHomogeneousFinZeroEquiv {R : Type*} [CommRing R] (w : Fin 0 → ℤ) :
    (weightedHomogeneousSubmodule R w 0).toAddSubgroup ≃+ R where
  toFun x := coeff 0 (x : MvPolynomial (Fin 0) R)
  invFun r := ⟨C r, by
    rw [Submodule.mem_toAddSubgroup, mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_C w r⟩
  left_inv x := Subtype.ext (eq_C_coeff_zero_of_fin_zero x.1).symm
  right_inv r := coeff_zero_C r
  map_add' x y := coeff_add _ _ _

/-- In no variables, the weighted-homogeneous part of a degree `k ≠ 0` is zero. -/
theorem eq_zero_of_weightedHomogeneous_fin_zero {R : Type*} [CommRing R] (w : Fin 0 → ℤ) {k : ℤ}
    (hk : k ≠ 0) (x : (weightedHomogeneousSubmodule R w k).toAddSubgroup) : x = 0 := by
  obtain ⟨φ, hφ⟩ := x
  have hφ' : IsWeightedHomogeneous w φ k := hφ
  have h0 : coeff 0 φ = 0 := by
    by_contra hne
    exact hk ((hφ' hne).symm.trans (map_zero _))
  exact Subtype.ext ((eq_C_coeff_zero_of_fin_zero φ).trans (by rw [h0, map_zero]; rfl))

variable (S : SymmetricSpectrum.HomotopySetting.{u} UnitarySpectrum.{u})
  (MU : UnitaryRingSpectrum.{u})
  (eMU : ∀ k : ℤ, (S.trueHomotopy k).obj MU.toMatrixGroupSpectrum ≃+
    MvPolynomial.weightedHomogeneousSubmodule ℤ (fun i : ℕ => 2 * ((i : ℤ) + 1)) k)
  (p : ℕ) [Fact p.Prime]

/-- Test (table of chromatic spectra, `n = 0`): `BP⟨0⟩` has `π_* = ℤ_(p)`, i.e.
`π₀ BP⟨0⟩ ≅ ℤ_(p)` and `π_k BP⟨0⟩ = 0` for `k ≠ 0` (the coefficients of `HZ_(p)`).
Catalogue: ht-not-table-of-chromatic-spectra-derived-from-bp-bp-n-e-n-p-n-b-n. -/
theorem truncatedBrownPeterson_zero_coeff (B : TruncatedBrownPeterson S MU eMU p 0) :
    Nonempty ((S.trueHomotopy 0).obj B.spectrum ≃+ Localization.AtPrime (Ideal.span {(p : ℤ)})) ∧
      ∀ k : ℤ, k ≠ 0 → Subsingleton ((S.trueHomotopy k).obj B.spectrum) :=
  ⟨⟨(B.coeff 0).trans (weightedHomogeneousFinZeroEquiv _)⟩, fun k hk =>
    ⟨fun _ _ => (B.coeff k).injective
      ((eq_zero_of_weightedHomogeneous_fin_zero _ hk _).trans
        (eq_zero_of_weightedHomogeneous_fin_zero _ hk _).symm)⟩⟩

end UnitarySpectrum

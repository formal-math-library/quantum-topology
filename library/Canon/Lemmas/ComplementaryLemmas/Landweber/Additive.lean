/-
The additive formal group law over the rational numbers is Landweber exact.
-/
import Canon.AlgebraicTopology.Chromatic.Landweber
import Canon.Lemmas.ComplementaryLemmas.Landweber.Coordinates

/-!
# The additive law over a `ℚ`-algebra is Landweber exact

Let `F` be the universal law over `L` and `S = R[b₀^{±1}, b₁, …]`.  The map `φ : L → S` that
classifies the generic transport of the additive law makes `S` a retract, as an algebra over `L`,
of the flat algebra `L ⊗ S`: over `L ⊗ S` the law `F` is the transport of the additive law by one
series with leading coefficient `b₀`.
-/

noncomputable section

universe u

open CategoryTheory FormalGroup TensorProduct

namespace ComplementaryLemmas.Landweber

variable {R : Type u} [CommRing R]

/-- The constant coefficient of the generic coordinate change is zero. -/
theorem constantCoeff_genericCoordinate :
    (FGL.genericCoordinate : PowerSeries (FGL.CoordinateChangeRing R)).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, FGL.genericCoordinate,
    PowerSeries.coeff_mk, if_pos rfl]

/-- The coefficients of the generic coordinate change are the variables. -/
theorem coeff_succ_genericCoordinate (i : ℕ) :
    PowerSeries.coeff (i + 1) (FGL.genericCoordinate : PowerSeries (FGL.CoordinateChangeRing R)) =
      algebraMap (MvPolynomial ℕ R) _ (MvPolynomial.X i) := by
  rw [FGL.genericCoordinate, PowerSeries.coeff_mk, if_neg i.succ_ne_zero, Nat.add_sub_cancel]

/-- The leading coefficient of the generic coordinate change is a unit. -/
theorem isUnit_coeff_one_genericCoordinate :
    IsUnit (PowerSeries.coeff 1
      (FGL.genericCoordinate : PowerSeries (FGL.CoordinateChangeRing R))) := by
  rw [coeff_succ_genericCoordinate 0]
  exact IsLocalization.map_units _
    (⟨MvPolynomial.X 0, 1, pow_one _⟩ : Submonoid.powers (MvPolynomial.X 0))

section UniversalProperty

variable {T : Type*} [CommRing T]

/-- A coordinate change over an algebra is the image of the generic one. -/
theorem exists_map_genericCoordinate_eq (ρ : R →+* T) {f : PowerSeries T}
    (hf : f.constantCoeff = 0) (hu : IsUnit (PowerSeries.coeff 1 f)) :
    ∃ χ : FGL.CoordinateChangeRing R →+* T, χ.comp (algebraMap R _) = ρ ∧
      PowerSeries.map χ FGL.genericCoordinate = f := by
  let ev : MvPolynomial ℕ R →+* T := MvPolynomial.eval₂Hom ρ fun i ↦ PowerSeries.coeff (i + 1) f
  have hev : IsUnit (ev (MvPolynomial.X 0)) := by
    simpa only [ev, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X] using hu
  refine ⟨IsLocalization.Away.lift (MvPolynomial.X 0) hev, ?_, ?_⟩
  · ext r
    rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply R (MvPolynomial ℕ R),
      IsLocalization.Away.lift_eq]
    exact MvPolynomial.eval₂_C _ _ _
  · ext n
    rw [PowerSeries.coeff_map]
    rcases n with _ | n
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_genericCoordinate, map_zero,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hf]
    · rw [coeff_succ_genericCoordinate, IsLocalization.Away.lift_eq]
      exact MvPolynomial.eval₂_X _ _ _

/-- A ring map from the ring of coordinate changes is determined by its restriction to the base
and by the image of the generic coordinate change. -/
theorem coordinateChangeRing_hom_ext {χ χ' : FGL.CoordinateChangeRing R →+* T}
    (h : χ.comp (algebraMap R _) = χ'.comp (algebraMap R _))
    (h' : PowerSeries.map χ FGL.genericCoordinate = PowerSeries.map χ' FGL.genericCoordinate) :
    χ = χ' := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (MvPolynomial.X 0 : MvPolynomial ℕ R))
    (MvPolynomial.ringHom_ext (fun r ↦ ?_) fun i ↦ ?_)
  · have := RingHom.congr_fun h r
    rwa [RingHom.comp_apply, RingHom.comp_apply,
      IsScalarTower.algebraMap_apply R (MvPolynomial ℕ R)] at this
  · have := congrArg (PowerSeries.coeff (i + 1)) h'
    rwa [PowerSeries.coeff_map, PowerSeries.coeff_map, coeff_succ_genericCoordinate] at this

end UniversalProperty

/-- Let `S` be an algebra over `R` with a coordinate change `b` that is universal among the
coordinate changes over algebras over `R`.  If `S` is a `ℚ`-algebra, the map from the ring of the
universal law to `S` that classifies the transport of the additive law along `b` is flat. -/
theorem flat_of_universal_coordinate {S L : Type u} [CommRing S] [Algebra ℚ S] [CommRing L]
    {F : FGL L} (hF : ∀ (T : Type u) [CommRing T] (H : FGL T),
      ∃! φ : L →+* T, (FGL.baseChange φ).obj F = H) (ρ : R →+* S) {b : PowerSeries S}
    (hb : b.constantCoeff = 0) (hu : IsUnit (PowerSeries.coeff 1 b))
    (hlift : ∀ (T : Type u) [CommRing T] (σ : R →+* T) (f : PowerSeries T), f.constantCoeff = 0 →
      IsUnit (PowerSeries.coeff 1 f) → ∃ χ : S →+* T, χ.comp ρ = σ ∧ PowerSeries.map χ b = f)
    (hext : ∀ χ : S →+* S, χ.comp ρ = ρ → PowerSeries.map χ b = b → χ = RingHom.id S)
    (φ : L →+* S) (hφ : (FGL.baseChange φ).obj F = FGL.transport ⟨𝔾ₐ⟩ b hb hu) : φ.Flat := by
  let _ : Algebra L S := φ.toAlgebra
  let ι : S →ₐ[ℤ] L ⊗[ℤ] S := Algebra.TensorProduct.includeRight
  let _ : Algebra ℚ (L ⊗[ℤ] S) := (ι.toRingHom.comp (algebraMap ℚ S)).toAlgebra
  let ψ : L ⊗[ℤ] S →ₐ[L] S :=
    Algebra.TensorProduct.lift (Algebra.ofId L S) (AlgHom.id ℤ S) fun _ _ ↦ mul_comm _ _
  have hψ (s : S) : ψ (ι s) = s :=
    (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans (by rw [map_one, one_mul, AlgHom.id_apply])
  -- the isomorphism over `L ⊗ S` with the leading coefficient of `b`
  let u := hu.map ι
  obtain ⟨e, he⟩ := exists_iso_additive ((FGL.baseChange (algebraMap L (L ⊗[ℤ] S))).obj F) u.unit
  have hu' : IsUnit (PowerSeries.coeff 1 e.hom) := he ▸ u.unit.isUnit
  obtain ⟨χ, hχ, hχ'⟩ := hlift _ (ι.toRingHom.comp ρ) e.hom e.constantCoeff_hom hu'
  -- `χ` is linear over `L`
  have h1 : χ.comp φ = algebraMap L (L ⊗[ℤ] S) := by
    refine (hF _ _).unique ?_ rfl
    have h3 := baseChange_transport χ (⟨𝔾ₐ⟩ : FGL S) b hb hu
      (by rw [hχ', e.constantCoeff_hom]) (by rw [hχ']; exact hu')
    have h4 := transport_eq_of_iso (F := ⟨𝔾ₐ⟩)
      (G := (FGL.baseChange (algebraMap L (L ⊗[ℤ] S))).obj F) e hu'
    rw [baseChange_comp, hφ, h3, baseChange_additive]
    simp only [hχ']
    exact h4
  -- `ψ` is a left inverse of `χ`
  have h2 : ψ.toRingHom.comp χ = RingHom.id S := by
    refine hext _ ?_ ?_
    · rw [RingHom.comp_assoc, hχ]
      exact RingHom.ext fun r ↦ hψ (ρ r)
    · have h5 : ψ.toRingHom.comp (algebraMap L (L ⊗[ℤ] S)) = φ := ψ.comp_algebraMap
      have h6 : PowerSeries.map ψ.toRingHom e.hom = b := hom_eq_of_coeff_one_eq
        (congrArg FGL.toFormalGroup (baseChange_additive ψ.toRingHom)) rfl
        (congrArg FGL.toFormalGroup ((baseChange_comp _ _ F).symm.trans (by rw [h5, hφ])))
        ((FGL.baseChange ψ.toRingHom).map
          (X := ⟨𝔾ₐ⟩) (Y := (FGL.baseChange (algebraMap L (L ⊗[ℤ] S))).obj F) e)
        (FGL.transportIso ⟨𝔾ₐ⟩ b hb hu)
        (by
          change PowerSeries.coeff 1 (PowerSeries.map ψ.toRingHom e.hom) = PowerSeries.coeff 1 b
          rw [PowerSeries.coeff_map, he]
          exact hψ _)
      refine Eq.trans (PowerSeries.ext fun n ↦ ?_) h6
      rw [← hχ', PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map]
      rfl
  have h7 : Module.Flat ℤ S := Module.Flat.trans ℤ ℚ S
  exact Module.Flat.of_retract (M := L ⊗[ℤ] S)
    { toFun := χ
      map_add' := map_add χ
      map_smul' := fun l s ↦ (congrArg χ (Algebra.smul_def l s)).trans
        ((map_mul χ _ _).trans ((congrArg (· * χ s) (RingHom.congr_fun h1 l)).trans
          (Algebra.smul_def l (χ s)).symm)) }
    ψ.toLinearMap (LinearMap.ext fun s ↦ RingHom.congr_fun h2 s)

/-- Every formal group law over a `ℚ`-algebra is Landweber exact. -/
theorem isLandweberFlat_of_rational [Algebra ℚ R] (G : FGL R) : G.IsLandweberFlat := by
  intro L _ F hF φ hφ
  let S := FGL.CoordinateChangeRing R
  let α : R →+* S := algebraMap R S
  let b : PowerSeries S := FGL.genericCoordinate
  have hb : b.constantCoeff = 0 := constantCoeff_genericCoordinate
  have hbu : IsUnit (PowerSeries.coeff 1 b) := isUnit_coeff_one_genericCoordinate
  obtain ⟨e, he⟩ := exists_iso_additive G 1
  have h0 {T : Type u} [CommRing T] (σ : R →+* T) : (PowerSeries.map σ e.hom).constantCoeff = 0 ∧
      (PowerSeries.map σ e.inv).constantCoeff = 0 := by
    simp_rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, e.constantCoeff_hom, e.constantCoeff_inv,
      map_zero, true_and]
  have hs {T : Type u} [CommRing T] {p : PowerSeries T} (hp : p.constantCoeff = 0) :
    PowerSeries.HasSubst p := PowerSeries.HasSubst.of_constantCoeff_zero' hp
  have h1 {T : Type u} [CommRing T] (σ : R →+* T) (p : PowerSeries T) :
      PowerSeries.subst (PowerSeries.map σ e.hom) (p.subst (PowerSeries.map σ e.inv)) = p := by
    rw [PowerSeries.subst_comp_subst_apply (hs (h0 σ).2) (hs (h0 σ).1),
      ← map_subst σ _ e.constantCoeff_hom, e.inv_subst_hom, PowerSeries.map_X, PowerSeries.X_subst]
  have h2 {T : Type u} [CommRing T] (σ : R →+* T) (p : PowerSeries T) :
      PowerSeries.subst (PowerSeries.map σ e.inv) (p.subst (PowerSeries.map σ e.hom)) = p := by
    rw [PowerSeries.subst_comp_subst_apply (hs (h0 σ).1) (hs (h0 σ).2),
      ← map_subst σ _ e.constantCoeff_inv, e.hom_subst_inv, PowerSeries.map_X, PowerSeries.X_subst]
  -- the isomorphism from the additive law to the generic transport of `G`
  let e' := Iso.trans ((FGL.baseChange α).map (X := ⟨𝔾ₐ⟩) (Y := G) e)
    (FGL.transportIso ((FGL.baseChange α).obj G) b hb hbu)
  have hc : (b.subst (PowerSeries.map α e.hom)).constantCoeff = 0 := e'.constantCoeff_hom
  have hu : IsUnit (PowerSeries.coeff 1 (b.subst (PowerSeries.map α e.hom))) := by
    rw [PowerSeries.coeff_one_subst_eq_mul _ _ (h0 α).1, PowerSeries.coeff_map, he,
      Units.val_one, map_one, mul_one]
    exact hbu
  refine flat_of_universal_coordinate hF α hc hu ?_ ?_ φ ?_
  · intro T _ σ f hf hfu
    have hg := PowerSeries.constantCoeff_subst_eq_zero (h0 σ).2 f hf
    obtain ⟨χ, hχ, hχ'⟩ := exists_map_genericCoordinate_eq σ hg (by
      rw [PowerSeries.coeff_one_subst_eq_mul _ _ (h0 σ).2]
      refine hfu.mul (IsUnit.of_mul_eq_one (PowerSeries.coeff 1 (PowerSeries.map σ e.hom)) ?_)
      rw [← PowerSeries.coeff_one_subst_eq_mul _ _ (h0 σ).1, ← map_subst σ _ e.constantCoeff_hom,
        e.inv_subst_hom, PowerSeries.map_X, PowerSeries.coeff_one_X])
    refine ⟨χ, hχ, ?_⟩
    have h4 : PowerSeries.map χ (PowerSeries.map α e.hom) = PowerSeries.map σ e.hom := by
      rw [← hχ]
      rfl
    rw [map_subst χ _ (h0 α).1, hχ', h4, h1]
  · intro χ h h'
    refine coordinateChangeRing_hom_ext h ?_
    have h4 : PowerSeries.map χ (PowerSeries.map α e.hom) = PowerSeries.map α e.hom := by
      nth_rw 2 [← h]
      rfl
    rw [map_subst χ _ (h0 α).1, h4] at h'
    have h5 := congrArg (PowerSeries.subst (PowerSeries.map α e.inv)) h'
    rw [h2, h2] at h5
    rw [h5, PowerSeries.map_id, id]
  · have h3 : ((FGL.baseChange α).obj ⟨𝔾ₐ⟩).transport (b.subst (PowerSeries.map α e.hom)) hc hu =
        G.genericTransport := transport_eq_of_iso e' hu
    rw [baseChange_additive] at h3
    exact hφ.trans h3.symm

/-- The additive formal group law over a `ℚ`-algebra is Landweber exact. -/
theorem isLandweberFlat_additive [Algebra ℚ R] : (⟨𝔾ₐ⟩ : FGL R).IsLandweberFlat :=
  isLandweberFlat_of_rational _

end ComplementaryLemmas.Landweber

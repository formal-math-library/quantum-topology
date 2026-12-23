import Canon.AlgebraicTopology.Chromatic.MoravaStabilizer.Basic
import Canon.RingTheory.FormalGroup.Height.Field.Sanity
import Canon.RingTheory.FormalGroup.PTypical.Sanity
import Canon.RingTheory.FormalGroup.LubinTate.Sanity

noncomputable section

universe u v

open CategoryTheory IsLocalRing

namespace FormalGroup.MoravaStabilizerSanity

open FormalGroup

/-- Characterisation: `Γₙ` is defined over `𝔽_p`; `σ^*Γₙ = Γₙ` for every ring map `σ`. -/
theorem baseChange_honda (p : ℕ) [Fact p.Prime] (n : ℕ) (σ : GaloisField p n →+* GaloisField p n) :
    (FGL.baseChange σ).obj (FGL.honda p n) = FGL.honda p n := by
  have hv : (σ ∘ fun i : ℕ+ ↦ if (i : ℕ) = n then (1 : GaloisField p n) else 0) =
      fun i : ℕ+ ↦ if (i : ℕ) = n then (1 : GaloisField p n) else 0 := by
    funext i
    simp only [Function.comp_apply]
    split_ifs <;> simp
  rw [FGL.honda, ← HeightFieldSanity.hazewinkelVAt_comp, hv]

/-- Test (in degree `2`): once `F_V` exists at `p = 2`, the coefficient of `XY` in `Γ₁` over
`𝔽₂` is `-1`; as `Γ₁(X, 0) = X`, this says `[2]_{Γ₁}(x) ≡ x²` modulo degree `3`. -/
theorem coeff_XY_honda_two_one
    (h : ∃ F : FGL (MvPolynomial ℕ+ ℤ), (hazewinkelLogV 2).subst
        (F.toFormalGroup.map (MvPolynomial.map (Int.castRingHom ℚ))).toPowerSeries =
      (hazewinkelLogV 2).subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) _) +
        (hazewinkelLogV 2).subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) _)) :
    MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
      (FGL.honda 2 1).toFormalGroup.toPowerSeries = -1 := by
  show MvPowerSeries.coeff _ (MvPowerSeries.map (MvPolynomial.eval₂Hom
    (Int.castRingHom (GaloisField 2 1)) fun i : ℕ+ ↦ if (i : ℕ) = 1 then 1 else 0)
      (FGL.hazewinkelV 2).toFormalGroup.toPowerSeries) = -1
  rw [MvPowerSeries.coeff_map, PTypicalSanity.coeff_XY_hazewinkelV h]
  simp

/-- Degenerate (`n = 0`, every `vᵢ ↦ 0`): once `F_V` exists at `p = 2`, the coefficient of `XY`
in `Γ₀` is `0`, as for the additive law `X + Y`; this separates `Γ₀` from `Γ₁`. -/
theorem coeff_XY_honda_two_zero
    (h : ∃ F : FGL (MvPolynomial ℕ+ ℤ), (hazewinkelLogV 2).subst
        (F.toFormalGroup.map (MvPolynomial.map (Int.castRingHom ℚ))).toPowerSeries =
      (hazewinkelLogV 2).subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) _) +
        (hazewinkelLogV 2).subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) _)) :
    MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
      (FGL.honda 2 0).toFormalGroup.toPowerSeries = 0 := by
  show MvPowerSeries.coeff _ (MvPowerSeries.map (MvPolynomial.eval₂Hom
    (Int.castRingHom (GaloisField 2 0)) fun i : ℕ+ ↦ if (i : ℕ) = 0 then 1 else 0)
      (FGL.hazewinkelV 2).toFormalGroup.toPowerSeries) = 0
  rw [MvPowerSeries.coeff_map, PTypicalSanity.coeff_XY_hazewinkelV h]
  simp

section LubinTate

variable {k : Type u} [Field k] {Γ : FGL k} {B : Type v} [CommRing B] [IsLocalRing B]
  [IsAdicComplete (maximalIdeal B) B]

/-- Non-instance: twisting a deformation `(G, i)` to `(G, i ∘ σ)` by `σ ≠ id` changes the point,
so points are not isomorphism classes of the law `G` alone. -/
theorem mk_ne_mk_galoisTwist (X : Def Γ B) (σ : k ≃+* k)
    (hσ : (FGL.baseChange (σ : k →+* k)).obj Γ = Γ) (hne : σ ≠ RingEquiv.refl k) :
    (Quotient.mk _ X : LubinTateSpace Γ B) ≠ Quotient.mk _ (X.galoisTwist σ hσ) := by
  intro h
  have he : IsIsomorphic X (X.galoisTwist σ hσ) := Quotient.exact h
  obtain ⟨e⟩ := he
  have hi := Def.StarIso.i_eq e.hom
  refine hne (RingEquiv.ext fun x ↦ ?_)
  have hx : X.i x = X.i (σ x) := RingHom.congr_fun hi x
  exact (X.i.injective hx).symm

/-- Characterisation (representability): for a universal deformation `(E, F, i)` of `(k, Γ)`,
`φ ↦ [φ^*(F, i)]` is a bijection from local maps `E → B` onto `Def(k, Γ)(B)`. -/
theorem lubinTateSpace_represented (U : UniversalDeformation.{u, v} Γ) :
    (∀ y : LubinTateSpace Γ B, ∃ (φ : U.E →+* B) (_ : IsLocalHom φ),
      (Quotient.mk _ (U.toDef.baseChange φ) : LubinTateSpace Γ B) = y) ∧
    ∀ (φ ψ : U.E →+* B) [IsLocalHom φ] [IsLocalHom ψ],
      (Quotient.mk _ (U.toDef.baseChange φ) : LubinTateSpace Γ B) =
        Quotient.mk _ (U.toDef.baseChange ψ) → φ = ψ := by
  refine ⟨Quotient.ind fun Y ↦ ?_, fun φ ψ hφ hψ h ↦ ?_⟩
  · obtain ⟨φ, ⟨hφ, ⟨f⟩⟩, -⟩ := U.isUniversal B Y
    exact ⟨φ, hφ, Quotient.sound (Nonempty.intro ((Groupoid.isoEquivHom _ _).symm f))⟩
  · have he : IsIsomorphic (U.toDef.baseChange φ) (U.toDef.baseChange ψ) := Quotient.exact h
    obtain ⟨e⟩ := he
    exact (U.isUniversal B (U.toDef.baseChange ψ)).unique ⟨hφ, ⟨e.hom⟩⟩ ⟨hψ, ⟨𝟙 _⟩⟩

end LubinTate

/-- Degenerate: a law over `𝔽_{p²}` has no deformation to `𝔽_p`, since a point carries a ring map
`𝔽_{p²} → 𝔽_p`, so `Def(𝔽_{p²}, Γ)(𝔽_p)` is empty. -/
theorem isEmpty_lubinTateSpace_zmod (p : ℕ) [Fact p.Prime] (Γ : FGL (GaloisField p 2)) :
    IsEmpty (LubinTateSpace Γ (ZMod p)) := by
  refine ⟨fun x ↦ ?_⟩
  induction x using Quotient.ind with
  | _ X =>
  have : Finite (ResidueField (ZMod p)) := Finite.of_surjective _ residue_surjective
  have hle := Nat.card_le_card_of_surjective _ (residue_surjective (R := ZMod p))
  have hle2 := Nat.card_le_card_of_injective _ X.i.injective
  rw [GaloisField.card p 2 two_ne_zero, Nat.card_zmod] at *
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have : p < p ^ 2 := by nlinarith
  omega

/-- Characterisation (functor of points, identity law): `Def(k, Γ)(id_B)` is the identity. -/
theorem lubinTateSpace_map_id {k : Type} [Field k] {Γ : FGL k} {B : Type} [CommRing B]
    [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B] :
    LubinTateSpace.map (Γ := Γ) (RingHom.id B) = id := by
  funext x
  induction x using Quotient.ind with
  | _ X => exact congrArg (Quotient.mk _) (LubinTateSanity.baseChange_id X)

section Morava

variable (p : ℕ) [Fact p.Prime]

/-- A morphism of `FG` is determined by its ring map and its two power series. -/
theorem fgHom_ext {n : ℕ} {X Y : FG.{0} p n} {f g : FG.Hom X Y} (h : f.ringHom = g.ringHom)
    (h₁ : FormalGroup.Iso.hom f.iso = FormalGroup.Iso.hom g.iso)
    (h₂ : FormalGroup.Iso.inv f.iso = FormalGroup.Iso.inv g.iso) : f = g := by
  obtain ⟨i, f⟩ := f
  obtain ⟨j, g⟩ := g
  obtain rfl : i = j := h
  exact congrArg (FG.Hom.mk i) (FormalGroup.Iso.ext h₁ h₂)

/-- `eqToHom` in `fgl(R)` has power series `x`. -/
theorem hom_eqToHom {R : Type*} [CommRing R] {A B : FGL R} (e : A = B) :
    FormalGroup.Iso.hom (eqToHom e) = PowerSeries.X := by
  subst e; rfl

/-- `eqToHom` in `fgl(R)` has inverse power series `x`. -/
theorem inv_eqToHom {R : Type*} [CommRing R] {A B : FGL R} (e : A = B) :
    FormalGroup.Iso.inv (eqToHom e) = PowerSeries.X := by
  subst e; rfl

/-- `eqToHom ≫ φ_*(eqToHom)` in `fgl(R)` has power series `x`. -/
theorem hom_eqToHom_comp_map {R : Type*} [CommRing R] (φ : R →+* R) {A B C : FGL R}
    (e₁ : A = (FGL.baseChange φ).obj B) (e₂ : B = C) :
    FormalGroup.Iso.hom (eqToHom e₁ ≫ (FGL.baseChange φ).map (eqToHom e₂)) = PowerSeries.X := by
  rw [eqToHom_map, eqToHom_trans, hom_eqToHom]

/-- `eqToHom ≫ φ_*(eqToHom)` in `fgl(R)` has inverse power series `x`. -/
theorem inv_eqToHom_comp_map {R : Type*} [CommRing R] (φ : R →+* R) {A B C : FGL R}
    (e₁ : A = (FGL.baseChange φ).obj B) (e₂ : B = C) :
    FormalGroup.Iso.inv (eqToHom e₁ ≫ (FGL.baseChange φ).map (eqToHom e₂)) = PowerSeries.X := by
  rw [eqToHom_map, eqToHom_trans, inv_eqToHom]

/-- The element `(σ, id : Γₙ = σ^*Γₙ)` of `𝔾ₙ` for `σ ∈ Gal(𝔽_{pⁿ}/𝔽_p)`. -/
def galoisAut {n : ℕ} (h : (FGL.honda p n).toFormalGroup.HasHeight p n)
    (σ : GaloisField p n ≃+* GaloisField p n) : Aut (FG.honda p n h) where
  hom := FG.Hom.mk (σ : GaloisField p n →+* GaloisField p n)
    (eqToHom (baseChange_honda p n σ).symm)
  inv := FG.Hom.mk (σ.symm : GaloisField p n →+* GaloisField p n)
    (eqToHom (baseChange_honda p n σ.symm).symm)
  hom_inv_id := fgHom_ext p (RingHom.ext fun x ↦ σ.apply_symm_apply x)
    (hom_eqToHom_comp_map (σ : GaloisField p n →+* GaloisField p n)
      (baseChange_honda p n σ).symm (baseChange_honda p n σ.symm).symm)
    (inv_eqToHom_comp_map (σ : GaloisField p n →+* GaloisField p n)
      (baseChange_honda p n σ).symm (baseChange_honda p n σ.symm).symm)
  inv_hom_id := fgHom_ext p (RingHom.ext fun x ↦ σ.symm_apply_apply x)
    (hom_eqToHom_comp_map (σ.symm : GaloisField p n →+* GaloisField p n)
      (baseChange_honda p n σ.symm).symm (baseChange_honda p n σ).symm)
    (inv_eqToHom_comp_map (σ.symm : GaloisField p n →+* GaloisField p n)
      (baseChange_honda p n σ.symm).symm (baseChange_honda p n σ).symm)

/-- Non-instance (`𝔾₂ ≠ S₂`): some element of `𝔾₂` has a nontrivial Galois part. -/
theorem exists_galois_moravaStabilizer (h : (FGL.honda p 2).toFormalGroup.HasHeight p 2) :
    ∃ g : MoravaStabilizer p 2 h,
      FG.Hom.ringHom (g : Aut (FG.honda p 2 h)).hom ≠ RingHom.id (GaloisField p 2) := by
  have hcard : Nat.card (GaloisField p 2 ≃ₐ[ZMod p] GaloisField p 2) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, GaloisField.finrank p two_ne_zero]
  have : Nontrivial (GaloisField p 2 ≃ₐ[ZMod p] GaloisField p 2) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; norm_num)
  obtain ⟨σ, hσ⟩ := exists_ne (1 : GaloisField p 2 ≃ₐ[ZMod p] GaloisField p 2)
  refine ⟨galoisAut p h σ.toRingEquiv, fun he ↦ hσ (AlgEquiv.ext fun x ↦ ?_)⟩
  have h1 : (σ.toRingEquiv : GaloisField p 2 →+* GaloisField p 2) x = x := RingHom.congr_fun he x
  simpa using h1

/-- Degenerate (`n = 1`, `Gal(𝔽_p/𝔽_p) = 1`): every element of `𝔾₁` has trivial Galois part. -/
theorem ringHom_moravaStabilizer_one (h : (FGL.honda p 1).toFormalGroup.HasHeight p 1)
    (g : MoravaStabilizer p 1 h) :
    FG.Hom.ringHom (g : Aut (FG.honda p 1 h)).hom = RingHom.id (GaloisField p 1) := by
  let e := GaloisField.equivZmodP p
  refine RingHom.ext fun (x : GaloisField p 1) ↦ ?_
  have hx : algebraMap (ZMod p) (GaloisField p 1) (e x) = x := by
    rw [← e.symm.commutes]
    simp
  have h2 : FG.Hom.ringHom (g : Aut (FG.honda p 1 h)).hom
      (algebraMap (ZMod p) (GaloisField p 1) (e x)) = algebraMap (ZMod p) (GaloisField p 1) (e x) :=
    RingHom.congr_fun (Subsingleton.elim ((FG.Hom.ringHom (g : Aut (FG.honda p 1 h)).hom).comp
      (algebraMap (ZMod p) (GaloisField p 1))) (algebraMap (ZMod p) (GaloisField p 1))) (e x)
  rw [hx] at h2
  exact h2

/-- Characterisation: `σ ∈ Gal(𝔽_{pⁿ}/𝔽_p)` acts on `f ∈ Sₙ` by applying `σ` to the
coefficients of `f(x)`. -/
theorem hom_galoisAction_apply {n : ℕ} (σ : GaloisField p n ≃+* GaloisField p n)
    (f : SmallMoravaStabilizer p n) :
    FormalGroup.Iso.hom (SmallMoravaStabilizer.galoisAction p n σ f).hom =
      PowerSeries.map (σ : GaloisField p n →+* GaloisField p n) (FormalGroup.Iso.hom f.hom) := by
  change FormalGroup.Iso.hom (eqToHom (baseChange_honda p n σ).symm ≫
    (FGL.baseChange (σ : GaloisField p n →+* GaloisField p n)).map f.hom ≫
      eqToHom (baseChange_honda p n σ)) = _
  change PowerSeries.subst (FormalGroup.Iso.hom (eqToHom (baseChange_honda p n σ).symm))
    (PowerSeries.subst (PowerSeries.map (σ : GaloisField p n →+* GaloisField p n)
      (FormalGroup.Iso.hom f.hom)) (FormalGroup.Iso.hom (eqToHom (baseChange_honda p n σ)))) = _
  rw [hom_eqToHom, hom_eqToHom, PowerSeries.X_subst]
  exact PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero'
    (FormalGroup.Iso.constantCoeff_hom
      ((FGL.baseChange (σ : GaloisField p n →+* GaloisField p n)).map f.hom)))

/-- Degenerate (`n = 1`, `Gal(𝔽_p/𝔽_p) = 1`): the Galois action on `S₁` is trivial. -/
theorem galoisAction_one : SmallMoravaStabilizer.galoisAction p 1 = 1 := by
  refine MonoidHom.ext fun σ ↦ ?_
  suffices hσ : σ = 1 by rw [hσ, map_one, MonoidHom.one_apply]
  let e := GaloisField.equivZmodP p
  refine RingEquiv.ext fun x ↦ ?_
  have hx : algebraMap (ZMod p) (GaloisField p 1) (e x) = x := by
    rw [← e.symm.commutes]
    simp
  have h2 := RingHom.congr_fun (Subsingleton.elim ((σ : GaloisField p 1 →+* GaloisField p 1).comp
    (algebraMap (ZMod p) (GaloisField p 1))) (algebraMap (ZMod p) (GaloisField p 1))) (e x)
  rw [RingHom.comp_apply, hx] at h2
  exact h2

end Morava

section DivisionAlgebra

variable (p : ℕ) [Fact p.Prime]

local notation "W₂" => WittVector p (GaloisField p 2)
local notation "K₂" => FractionRing (WittVector p (GaloisField p 2))

/-- `ξ² = p` in `O_{D₂}`, i.e. `Π² = p`. -/
theorem hondaUniformizer_sq :
    hondaUniformizer p 2 * hondaUniformizer p 2 = Matrix.scalar (Fin 2) (p : W₂) := by
  ext i j : 1
  rw [Matrix.scalar_apply, Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;> simp [hondaUniformizer, Matrix.mul_apply, Fin.sum_univ_two]

/-- Characterisation: `ξ w = w^σ ξ` in `O_{D₂}`, i.e. `Π ω(a) = ω(σa) Π`, `σ = W(Frob)`. -/
theorem hondaUniformizer_mul_frobeniusDiag (a : W₂) :
    hondaUniformizer p 2 * hondaFrobeniusDiag p 2 a =
      hondaFrobeniusDiag p 2 (WittVector.map (frobenius (GaloisField p 2) p) a) *
        hondaUniformizer p 2 := by
  have hσ : WittVector.map (frobenius (GaloisField p 2) p)
      (WittVector.map (frobenius (GaloisField p 2) p) a) = a := by
    let _ : Fintype (GaloisField p 2) := Fintype.ofFinite _
    ext m
    rw [WittVector.map_coeff, WittVector.map_coeff, frobenius_def, frobenius_def, ← pow_mul,
      ← sq, ← GaloisField.card p 2 two_ne_zero, ← Fintype.card_eq_nat_card, FiniteField.pow_card]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hondaUniformizer, hondaFrobeniusDiag, hσ, mul_comm]

/-- Degenerate (`n = 1`): `Π = p`, so `O_{D₁} = W(𝔽_p) = ℤ_p` is commutative and `D₁ = ℚ_p`. -/
theorem hondaUniformizer_one :
    hondaUniformizer p 1 = Matrix.scalar (Fin 1) (p : WittVector p (GaloisField p 1)) := by
  ext i j : 1
  rw [Matrix.scalar_apply]
  fin_cases i
  fin_cases j
  simp [hondaUniformizer]

/-- The `2 × 2` matrices over `W(𝔽_{p²})` with lower-left entry divisible by `p`. -/
def lowerLeftDvd : Subring (Matrix (Fin 2) (Fin 2) W₂) where
  carrier := {M | (p : W₂) ∣ M 1 0}
  mul_mem' {M N} hM hN := by
    simp only [Set.mem_ofPred_eq, Matrix.mul_apply, Fin.sum_univ_two] at *
    exact dvd_add (dvd_mul_of_dvd_left hM _) (dvd_mul_of_dvd_right hN _)
  one_mem' := by simp
  add_mem' {M N} hM hN := by
    simp only [Set.mem_ofPred_eq, Matrix.add_apply] at *
    exact dvd_add hM hN
  zero_mem' := by simp
  neg_mem' {M} hM := by
    simp only [Set.mem_ofPred_eq, Matrix.neg_apply] at *
    exact (dvd_neg).mpr hM

/-- Non-instance: `O_{D₂}` is a proper order, the matrix unit `E₁₀` is not in it (every element
has lower-left entry in `pW`, and `p` is not a unit of `W(𝔽_{p²})`). -/
theorem single_one_zero_not_mem_hondaMaximalOrder :
    Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : W₂) ∉ hondaMaximalOrder p 2 := by
  have hle : hondaMaximalOrder p 2 ≤ lowerLeftDvd p := by
    refine Subring.closure_le.mpr ?_
    rintro M (⟨w, rfl⟩ | hM)
    · show (p : W₂) ∣ hondaFrobeniusDiag p 2 w 1 0
      simp [hondaFrobeniusDiag]
    · rw [Set.mem_singleton_iff.mp hM]
      show (p : W₂) ∣ hondaUniformizer p 2 1 0
      simp [hondaUniformizer]
  intro h
  have h1 : (p : W₂) ∣ Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : W₂) 1 0 := hle h
  rw [Matrix.single_apply_same] at h1
  have hu := (isUnit_of_dvd_one h1).map (WittVector.constantCoeff (p := p) (R := GaloisField p 2))
  simp at hu

/-- `Π` as a unit of `D₂`, with inverse `p⁻¹Π`. -/
def uniformizerUnit : (hondaDivisionAlgebra p 2)ˣ where
  val := ⟨(algebraMap W₂ K₂).mapMatrix (hondaUniformizer p 2), Subring.subset_closure
    (Or.inl (Subring.mem_map.mpr ⟨hondaUniformizer p 2, Subring.subset_closure (Or.inr rfl), rfl⟩))⟩
  inv := ⟨Matrix.scalar (Fin 2) (p : K₂)⁻¹ * (algebraMap W₂ K₂).mapMatrix (hondaUniformizer p 2),
    Subring.mul_mem _ (Subring.subset_closure (Or.inr rfl)) (Subring.subset_closure
      (Or.inl (Subring.mem_map.mpr
        ⟨hondaUniformizer p 2, Subring.subset_closure (Or.inr rfl), rfl⟩)))⟩
  val_inv := by
    have hp0 := WittVector.FractionRing.p_nonzero (p := p) (R := GaloisField p 2)
    apply Subtype.ext
    show (algebraMap W₂ K₂).mapMatrix (hondaUniformizer p 2) * (Matrix.scalar (Fin 2) (p : K₂)⁻¹ *
      (algebraMap W₂ K₂).mapMatrix (hondaUniformizer p 2)) = 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hondaUniformizer, Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, hp0]
  inv_val := by
    have hp0 := WittVector.FractionRing.p_nonzero (p := p) (R := GaloisField p 2)
    apply Subtype.ext
    show Matrix.scalar (Fin 2) (p : K₂)⁻¹ * (algebraMap W₂ K₂).mapMatrix (hondaUniformizer p 2) *
      (algebraMap W₂ K₂).mapMatrix (hondaUniformizer p 2) = 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hondaUniformizer, Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, hp0]

/-- Test (normalisation): `v(ξ) = 1/2` in `D₂`. -/
theorem hondaValuation_uniformizer : hondaValuation p 2 (uniformizerUnit p) = 1 / 2 := by
  have key : IsGreatest {k : ℤ | ∃ (q : ℤ) (r : Fin 2), ∃ y ∈ hondaMaximalOrder p 2,
      k = (2 : ℕ) * q + (r : ℕ) ∧ (algebraMap W₂ K₂).mapMatrix (hondaUniformizer p 2) =
        Matrix.scalar (Fin 2) ((p : K₂) ^ q) *
          (algebraMap W₂ K₂).mapMatrix (hondaUniformizer p 2 ^ (r : ℕ) * y)} 1 := by
    refine ⟨⟨0, 1, 1, Subring.one_mem _, by simp, by simp⟩, ?_⟩
    rintro k ⟨q, r, y, -, rfl, hxy⟩
    by_contra hk
    have hr := r.isLt
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, q = (m : ℤ) + 1 := ⟨(q - 1).toNat, by omega⟩
    rw [← Nat.cast_succ, zpow_natCast] at hxy
    have h01 := congrFun (congrFun hxy 0) 1
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.scalar_apply,
      Matrix.diagonal_mul] at h01
    have hPi : hondaUniformizer p 2 0 1 = 1 := by simp [hondaUniformizer]
    rw [hPi, ← map_natCast (algebraMap W₂ K₂) p, ← map_pow, ← map_mul] at h01
    have h4 := congrArg WittVector.constantCoeff (IsFractionRing.injective W₂ K₂ h01)
    rw [map_one, map_mul, map_pow, map_natCast, CharP.cast_eq_zero (GaloisField p 2) p,
      zero_pow (Nat.succ_ne_zero m), zero_mul] at h4
    exact one_ne_zero h4
  have e : hondaValuation p 2 (uniformizerUnit p) = ((sSup {k : ℤ | ∃ (q : ℤ) (r : Fin 2),
      ∃ y ∈ hondaMaximalOrder p 2, k = (2 : ℕ) * q + (r : ℕ) ∧
        (algebraMap W₂ K₂).mapMatrix (hondaUniformizer p 2) =
          Matrix.scalar (Fin 2) ((p : K₂) ^ q) *
            (algebraMap W₂ K₂).mapMatrix (hondaUniformizer p 2 ^ (r : ℕ) * y)} : ℤ) : ℚ) /
      ((2 : ℕ) : ℚ) := rfl
  rw [e, key.csSup_eq]
  norm_num

end DivisionAlgebra

end FormalGroup.MoravaStabilizerSanity

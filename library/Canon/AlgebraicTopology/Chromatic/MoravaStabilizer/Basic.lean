import Canon.RingTheory.FormalGroup.Height.Field
import Canon.RingTheory.FormalGroup.LubinTate
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.FieldTheory.Finite.GaloisField

noncomputable section

universe u v w

open CategoryTheory IsLocalRing

namespace FormalGroup

variable (p : ℕ) [Fact p.Prime] (n : ℕ)

local notation "W" => WittVector p (GaloisField p n)
local notation "K" => FractionRing (WittVector p (GaloisField p n))
local notation "𝔽ₚₙ" => GaloisField p n

/-- The Honda formal group law `Γₙ` of height `n` over `𝔽_{pⁿ}`: the `p`-typical law `F_v`
classified by `vₙ ↦ 1`, `vᵢ ↦ 0` (`i ≠ n`), the unique `p`-typical law with `[p](x) = x^{pⁿ}`.
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, §3.1, unnumbered (prose).
See more: Rezk, Notes on the Hopkins–Miller theorem, Example 3.8.
Catalogue: ht-def-honda-formal-group-law. -/
def FGL.honda : FGL (GaloisField p n) :=
  FGL.hazewinkelVAt p fun i ↦ if (i : ℕ) = n then 1 else 0

/-- The object `(𝔽_{pⁿ}, Γₙ)` of `FG`, given that `Γₙ` has height `n`.
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, Definition 3.2.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 5.41, part 1.
See more: Rezk, Notes on the Hopkins–Miller theorem, §2, unnumbered.
See more: Behrens, Topological modular and automorphic forms, p. 28, unnumbered.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 5.41, part 2.
Catalogue: ht-def-morava-stabilizer-group. -/
def FG.honda (h : (FGL.honda p n).toFormalGroup.HasHeight p n) : FG.{0} p n where
  k := GaloisField p n
  Γ := FGL.honda p n
  hasHeight := h

/-- The (big, extended) Morava stabilizer group `𝔾ₙ = Aut(𝔽_{pⁿ}, Γₙ)` in `FG`: pairs `(σ, f)` of
`σ ∈ Gal(𝔽_{pⁿ}/𝔽_p)` and `f : Γₙ ≅ σ^*Γₙ`, an extension `Sₙ ⋊ Gal` of the Galois group by
`Sₙ = Aut_{𝔽_{pⁿ}}(Γₙ)`.
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, Definition 3.2.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 5.41, part 1.
See more: Rezk, Notes on the Hopkins–Miller theorem, §2, unnumbered.
See more: Behrens, Topological modular and automorphic forms, p. 28, unnumbered.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 5.41, part 2.
Catalogue: ht-def-morava-stabilizer-group. -/
abbrev MoravaStabilizer (h : (FGL.honda p n).toFormalGroup.HasHeight p n) : Type :=
  Aut (FG.honda p n h)

/-- The (small) Morava stabilizer group `Sₙ = Aut_{𝔽_{pⁿ}}(Γₙ)`: the automorphisms of the Honda
law over `𝔽_{pⁿ}`, the kernel of `𝔾ₙ → Gal(𝔽_{pⁿ}/𝔽_p)`.
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, Definition 3.2.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 5.41, part 1.
Catalogue: ht-def-morava-stabilizer-group. -/
abbrev SmallMoravaStabilizer : Type :=
  Aut (FGL.honda p n)

/-- The action of `Gal(𝔽_{pⁿ}/𝔽_p)` on `Sₙ` through the coefficients: `σ · f = σ_* f`, an
automorphism of `σ^*Γₙ = Γₙ` (`Γₙ` is defined over `𝔽_p`), so that `𝔾ₙ ≅ Sₙ ⋊ Gal`.
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, Definition 3.2.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 5.41, part 1.
Catalogue: ht-def-morava-stabilizer-group. -/
def SmallMoravaStabilizer.galoisAction :
    (GaloisField p n ≃+* GaloisField p n) →* MulAut (SmallMoravaStabilizer p n) :=
  have hσ (σ : 𝔽ₚₙ →+* 𝔽ₚₙ) :
      (FGL.baseChange σ).obj (FGL.honda p n) = FGL.honda p n := by
    have key (v : ℕ+ → 𝔽ₚₙ) (hv : ∀ i, σ (v i) = v i) :
        (FGL.baseChange σ).obj (FGL.hazewinkelVAt p v) = FGL.hazewinkelVAt p v := by
      change (FGL.baseChange (σ.comp (MvPolynomial.eval₂Hom (Int.castRingHom 𝔽ₚₙ) v))).obj
          (FGL.hazewinkelV p) =
        (FGL.baseChange (MvPolynomial.eval₂Hom (Int.castRingHom 𝔽ₚₙ) v)).obj (FGL.hazewinkelV p)
      congr 2
      apply MvPolynomial.ringHom_ext
      · intro r
        simp
      · intro i
        simp [hv]
    unfold FGL.honda
    exact key _ fun i ↦ by split_ifs <;> simp
  have hX {A B : FGL (GaloisField p n)} (e : A = B) :
      FormalGroup.Iso.hom (eqToHom e) = PowerSeries.X ∧
        FormalGroup.Iso.inv (eqToHom e) = PowerSeries.X := by
    subst e
    exact ⟨rfl, rfl⟩
  letI : SMul (𝔽ₚₙ ≃+* 𝔽ₚₙ) (SmallMoravaStabilizer p n) :=
    ⟨fun σ f ↦ (eqToIso (hσ σ)).symm ≪≫ (FGL.baseChange (σ : 𝔽ₚₙ →+* 𝔽ₚₙ)).mapIso f ≪≫
      eqToIso (hσ σ)⟩
  have hsmul (σ : 𝔽ₚₙ ≃+* 𝔽ₚₙ) (f : SmallMoravaStabilizer p n) :
      (σ • f).hom = eqToHom (hσ σ).symm ≫ (FGL.baseChange (σ : 𝔽ₚₙ →+* 𝔽ₚₙ)).map f.hom ≫
        eqToHom (hσ σ) := by
    change ((eqToIso (hσ σ)).symm ≪≫ (FGL.baseChange (σ : 𝔽ₚₙ →+* 𝔽ₚₙ)).mapIso f ≪≫
      eqToIso (hσ σ)).hom = _
    simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.inv, eqToIso.hom]
    rfl
  have hser (σ : 𝔽ₚₙ ≃+* 𝔽ₚₙ) (f : SmallMoravaStabilizer p n) :
      FormalGroup.Iso.hom (σ • f).hom =
          PowerSeries.map (σ : 𝔽ₚₙ →+* 𝔽ₚₙ) (FormalGroup.Iso.hom f.hom) ∧
        FormalGroup.Iso.inv (σ • f).hom =
          PowerSeries.map (σ : 𝔽ₚₙ →+* 𝔽ₚₙ) (FormalGroup.Iso.inv f.hom) := by
    have hs (q : PowerSeries (GaloisField p n)) (hq : q.constantCoeff = 0) :
        PowerSeries.subst q (PowerSeries.X : PowerSeries 𝔽ₚₙ) = q :=
      PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero' hq)
    rw [hsmul]
    refine ⟨?_, ?_⟩
    · change PowerSeries.subst (FormalGroup.Iso.hom (eqToHom (hσ σ).symm))
        (PowerSeries.subst (PowerSeries.map (σ : 𝔽ₚₙ →+* 𝔽ₚₙ) (FormalGroup.Iso.hom f.hom))
          (FormalGroup.Iso.hom (eqToHom (hσ σ)))) = _
      rw [(hX _).1, (hX _).1, PowerSeries.X_subst, hs]
      exact FormalGroup.Iso.constantCoeff_hom ((FGL.baseChange (σ : 𝔽ₚₙ →+* 𝔽ₚₙ)).map f.hom)
    · change PowerSeries.subst (PowerSeries.subst (FormalGroup.Iso.inv (eqToHom (hσ σ)))
        (PowerSeries.map (σ : 𝔽ₚₙ →+* 𝔽ₚₙ) (FormalGroup.Iso.inv f.hom)))
          (FormalGroup.Iso.inv (eqToHom (hσ σ).symm)) = _
      rw [(hX _).2, (hX _).2, PowerSeries.X_subst, hs]
      exact FormalGroup.Iso.constantCoeff_inv ((FGL.baseChange (σ : 𝔽ₚₙ →+* 𝔽ₚₙ)).map f.hom)
  have hext {f g : SmallMoravaStabilizer p n}
      (h₁ : FormalGroup.Iso.hom f.hom = FormalGroup.Iso.hom g.hom)
      (h₂ : FormalGroup.Iso.inv f.hom = FormalGroup.Iso.inv g.hom) : f = g :=
    CategoryTheory.Iso.ext (FormalGroup.Iso.ext h₁ h₂)
  letI : MulDistribMulAction (𝔽ₚₙ ≃+* 𝔽ₚₙ) (SmallMoravaStabilizer p n) :=
    { one_smul f := hext
        (by
          rw [(hser 1 f).1]
          exact PowerSeries.ext fun m ↦ by
            simp only [PowerSeries.coeff_map, RingEquiv.coe_toRingHom, RingAut.one_apply])
        (by
          rw [(hser 1 f).2]
          exact PowerSeries.ext fun m ↦ by
            simp only [PowerSeries.coeff_map, RingEquiv.coe_toRingHom, RingAut.one_apply])
      mul_smul σ τ f := hext
        (by
          rw [(hser (σ * τ) f).1, (hser σ (τ • f)).1, (hser τ f).1]
          exact PowerSeries.ext fun m ↦ by
            simp only [PowerSeries.coeff_map, RingEquiv.coe_toRingHom, RingAut.mul_apply])
        (by
          rw [(hser (σ * τ) f).2, (hser σ (τ • f)).2, (hser τ f).2]
          exact PowerSeries.ext fun m ↦ by
            simp only [PowerSeries.coeff_map, RingEquiv.coe_toRingHom, RingAut.mul_apply])
      smul_mul σ f g := hext
        (by
          rw [(hser σ (f * g)).1]
          change PowerSeries.map _ ((FormalGroup.Iso.hom f.hom).subst (FormalGroup.Iso.hom g.hom)) =
            (FormalGroup.Iso.hom (σ • f).hom).subst (FormalGroup.Iso.hom (σ • g).hom)
          rw [(hser σ f).1, (hser σ g).1]
          exact PowerSeries.map_subst
            (PowerSeries.HasSubst.of_constantCoeff_zero' g.hom.constantCoeff_hom) _)
        (by
          rw [(hser σ (f * g)).2]
          change PowerSeries.map _ ((FormalGroup.Iso.inv g.hom).subst (FormalGroup.Iso.inv f.hom)) =
            (FormalGroup.Iso.inv (σ • g).hom).subst (FormalGroup.Iso.inv (σ • f).hom)
          rw [(hser σ f).2, (hser σ g).2]
          exact PowerSeries.map_subst
            (PowerSeries.HasSubst.of_constantCoeff_zero' f.hom.constantCoeff_inv) _)
      smul_one σ := hext
        (by rw [(hser σ 1).1]; exact PowerSeries.map_X _)
        (by rw [(hser σ 1).2]; exact PowerSeries.map_X _) }
  MulDistribMulAction.toMulAut _ _

/-- The Lubin–Tate deformation space `Def(k, Γ)` on a complete local ring `B`: deformations
`(G, i)` of `(k, Γ)` to `B` modulo `⋆`-isomorphism (`i` is part of the point).
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, (2.7).
Catalogue: ht-con-lubin-tate-deformation-space. -/
def LubinTateSpace {k : Type u} [Field k] (Γ : FGL k) (B : Type v) [CommRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B] : Type _ :=
  Quotient (isIsomorphicSetoid (Def Γ B))

/-- The action `Def(k, Γ)(B) → Def(k, Γ)(C)`, `[X] ↦ [φ^*X]`, of a local map `φ : B → C` of
complete local rings: `Def(k, Γ)` is a functor on complete local rings.
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, (2.7).
Catalogue: ht-con-lubin-tate-deformation-space. -/
def LubinTateSpace.map {k : Type u} [Field k] {Γ : FGL k} {B : Type v} [CommRing B]
    [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B] {C : Type w} [CommRing C]
    [IsLocalRing C] [IsAdicComplete (maximalIdeal C) C] (φ : B →+* C) [IsLocalHom φ] :
    LubinTateSpace Γ B → LubinTateSpace Γ C :=
  Quotient.map (Def.baseChange φ) fun X Y ⟨e⟩ ↦ (fun f : Def.StarIso X Y ↦
    ⟨(Groupoid.isoEquivHom _ _).symm (show Def.StarIso (X.baseChange φ) (Y.baseChange φ) from
      { iso := (FGL.baseChange φ).map f.iso
        i_eq := congrArg (ResidueField.map φ).comp f.i_eq
        map_residue := by
          have h := congrArg (PowerSeries.map (ResidueField.map φ)) f.map_residue
          rw [PowerSeries.map_X] at h
          refine Eq.trans (PowerSeries.ext fun m ↦ ?_) h
          change residue C (φ _) = _
          simp only [PowerSeries.coeff_map, ResidueField.map_residue]
          rfl })⟩) e.hom

/-- `ω(w) = diag(w, σw, …, σⁿ⁻¹w)` for `w ∈ W(𝔽_{pⁿ})`, `σ = W(Frob)`: the image of
`w ∈ O_{Dₙ}`.
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, §3.2.1, unnumbered,
prose.
Catalogue: ht-def-the-division-algebra-dn-and-its-valuation. -/
def hondaFrobeniusDiag (a : W) : Matrix (Fin n) (Fin n) W :=
  Matrix.diagonal fun i ↦ (⇑(WittVector.map (frobenius (GaloisField p n) p)))^[(i : ℕ)] a

/-- `Π`, the image of `ξ = S ∈ O_{Dₙ}`: `Π e₀ = p eₙ₋₁` and `Π eᵢ = eᵢ₋₁`, so `Πⁿ = p` and
`Π ω(w) = ω(σw) Π`.
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, §3.2.1, unnumbered,
prose.
Catalogue: ht-def-the-division-algebra-dn-and-its-valuation. -/
def hondaUniformizer : Matrix (Fin n) (Fin n) W :=
  Matrix.of fun i j ↦
    if (j : ℕ) = i + 1 then 1 else if (i : ℕ) + 1 = n ∧ (j : ℕ) = 0 then (p : W) else 0

/-- The ring of integers `O_{Dₙ} = W⟨S⟩/(Sⁿ = p, S w = w^σ S) ≅ End_{𝔽_{pⁿ}}(Γₙ)`: the subring
generated by `ω(W)` and `Π`.
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, §3.2.1, unnumbered,
prose.
Catalogue: ht-def-the-division-algebra-dn-and-its-valuation. -/
def hondaMaximalOrder : Subring (Matrix (Fin n) (Fin n) W) :=
  Subring.closure (Set.range (hondaFrobeniusDiag p n) ∪ {hondaUniformizer p n})

/-- The division algebra `Dₙ = ℚ ⊗ End_{𝔽_{pⁿ}}(Γₙ) = O_{Dₙ}[1/p]`, central over `ℚ_p` of
invariant `1/n`: the subring of matrices over `Frac W` generated by `O_{Dₙ}` and `p⁻¹`.
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, §3.2.1, unnumbered,
prose.
Catalogue: ht-def-the-division-algebra-dn-and-its-valuation. -/
def hondaDivisionAlgebra : Subring (Matrix (Fin n) (Fin n) K) :=
  Subring.closure ((((hondaMaximalOrder p n).map (algebraMap W K).mapMatrix : Subring _) : Set _) ∪
    {Matrix.scalar (Fin n) (p : K)⁻¹})

/-- The valuation `v : Dₙˣ → n⁻¹ℤ`, `v(ξ) = 1/n`: `v(x) = k/n` for the largest `k = nq + r`
(`0 ≤ r < n`) with `x ∈ p^q Πʳ O_{Dₙ}`. The characterization `O_{Dₙ} = {v ≥ 0}` is stated
separately.
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, §3.2.1, unnumbered,
prose.
Catalogue: ht-def-the-division-algebra-dn-and-its-valuation. -/
def hondaValuation (x : (hondaDivisionAlgebra p n)ˣ) : ℚ :=
  (sSup {k : ℤ | ∃ (q : ℤ) (r : Fin n), ∃ y ∈ hondaMaximalOrder p n, k = n * q + (r : ℕ) ∧
    ((x : hondaDivisionAlgebra p n) : Matrix (Fin n) (Fin n) K) =
      Matrix.scalar (Fin n) ((p : K) ^ q) *
        (algebraMap W K).mapMatrix (hondaUniformizer p n ^ (r : ℕ) * y)} : ℤ) / n

end FormalGroup

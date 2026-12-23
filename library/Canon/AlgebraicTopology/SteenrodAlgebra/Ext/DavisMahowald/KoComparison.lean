import Canon.AlgebraicTopology.AdamsSpectralSequence.Resolution
import Canon.AlgebraicTopology.SteenrodAlgebra.Ext.DavisMahowald.AOne
import Canon.AlgebraicTopology.SteenrodAlgebra.Ext.DavisMahowald.ATwo

universe w v u

noncomputable section

open CategoryTheory Limits CategoryTheory.Pretriangulated MonoidalCategory MvPolynomial
  TensorProduct

namespace ConnectiveKTheory

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [CategoryTheory.Pretriangulated C] [MonoidalCategory C]
  {K : ConnectiveKTheory} {S : SymmetricSpectrum.HomotopySetting.{w} OrthogonalSpectrum.{0}}
  {γ : OrthogonalSpectrum.{0} ⥤ C} [γ.IsLocalization S.stableEquivalence]
  {sphereIso : γ.obj S.sphere ≅ 𝟙_ C} {suspIso : S.susp ⋙ γ ≅ γ ⋙ shiftFunctor C (1 : ℤ)} {H : C}

/-- The pairing `ku_σ ∧ ku_σ' → ku_{σ+σ'}` of Adams covers lifting the ring product `μ` of `ku`:
maps `Y_σ ⊗ Y_σ' → Y_τ` (`τ = σ + σ'`, `σ, σ' ≥ 0`) equal to `μ` at `σ = σ' = 0` through
`Y₀ ≅ ku`, and compatible with the tower maps `a : Y_{σ+1} → Y_σ` in each variable.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §3.2, unnumbered (equations
(3.3)-(3.4), p. 130).
Catalogue: ht-con-the-pairing-of-adams-covers-ku-sigma-ku-sigma-ku-sigma-sigma. -/
structure AdamsTower.CoverPairing (A : K.AdamsTower S γ sphereIso suspIso H)
    (μ : γ.obj K.toMatrixGroupRingSpectrum.toMatrixGroupSpectrum ⊗
      γ.obj K.toMatrixGroupRingSpectrum.toMatrixGroupSpectrum ⟶
        γ.obj K.toMatrixGroupRingSpectrum.toMatrixGroupSpectrum) where
  /-- `ku_σ ∧ ku_σ' → ku_τ`. -/
  pair : ∀ σ σ' τ : ℤ, 0 ≤ σ → 0 ≤ σ' → σ + σ' = τ →
    (A.resolution.Y σ ⊗ A.resolution.Y σ' ⟶ A.resolution.Y τ)
  /-- At `σ = σ' = 0` it is `μ`. -/
  pair_zero : pair 0 0 0 le_rfl le_rfl (add_zero 0) ≫ A.resolution.base.hom =
    (A.resolution.base.hom ⊗ₘ A.resolution.base.hom) ≫ μ
  /-- Compatibility with `a` in the first variable. -/
  pair_left : ∀ σ σ' τ (h : 0 ≤ σ) (h' : 0 ≤ σ') (hτ : σ + σ' = τ),
    pair (σ + 1) σ' (τ + 1) (by omega) h' (by omega) ≫ A.resolution.a τ (τ + 1) rfl =
      A.resolution.a σ (σ + 1) rfl ▷ A.resolution.Y σ' ≫ pair σ σ' τ h h' hτ
  /-- Compatibility with `a` in the second variable. -/
  pair_right : ∀ σ σ' τ (h : 0 ≤ σ) (h' : 0 ≤ σ') (hτ : σ + σ' = τ),
    pair σ (σ' + 1) (τ + 1) h (by omega) (by omega) ≫ A.resolution.a τ (τ + 1) rfl =
      A.resolution.Y σ ◁ A.resolution.a σ' (σ' + 1) rfl ≫ pair σ σ' τ h h' hτ

end ConnectiveKTheory

section ExtMap

variable {R C L : Type*} {N N' : Type w} [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]
  [AddCommGroup L] [Module R L] [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']

/-- `Ext^s_C(L, N) → Ext^s_C(L, N')` induced by a chain map `f : X^• → X'^•` of comodule
maps between injective resolutions, by post-composition on `Hom_C(L, X^•)`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Definition 3.23.
Catalogue: ht-def-the-ko-module-g. -/
def LeftComodule.extMap (P : LeftComodule R C L) {Q : LeftComodule R C N}
    {Q' : LeftComodule R C N'} {I : Q.InjectiveResolution} {I' : Q'.InjectiveResolution}
    (f : I.X ⟶ I'.X) (hf : ∀ s, (f.f s).hom ∈ (I.comod s).hom (I'.comod s)) (s : ℕ) :
    P.Ext I s ⟶ P.Ext I' s :=
  HomologicalComplex.homologyMap (CochainComplex.ofHom (X := P.homComplex I) (Y := P.homComplex I')
    (fun s ↦ ModuleCat.ofHom ((LinearMap.llcomp R L _ _ (f.f s).hom).restrict fun g hg ↦ by
      have hf' : (I'.comod s).coact ∘ₗ (f.f s).hom = (f.f s).hom.lTensor C ∘ₗ (I.comod s).coact :=
        hf s
      have hg' : (I.comod s).coact ∘ₗ g = g.lTensor C ∘ₗ P.coact := hg
      show (I'.comod s).coact ∘ₗ ((f.f s).hom ∘ₗ g) = ((f.f s).hom ∘ₗ g).lTensor C ∘ₗ P.coact
      rw [← LinearMap.comp_assoc, hf', LinearMap.comp_assoc, hg', LinearMap.lTensor_comp,
        LinearMap.comp_assoc]))
    (fun s ↦ ModuleCat.hom_ext (LinearMap.ext fun g ↦ Subtype.ext (LinearMap.ext fun x ↦ by
      have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (f.comm s (s + 1))) (g.1 x)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
      simp only [LeftComodule.homComplex, CochainComplex.of_d]
      exact h)))) s

end ExtMap

namespace SteenrodAlgebra.DavisMahowald

open AOne

/-- The pairing (3.3) `Ω^σ_{A(1)_*}(E(ξ₁²)) ⊗ Ω^σ'_{A(1)_*}(E(ξ₁²)) → Ω^{σ+σ'}_{A(1)_*}(E(ξ₁²))`:
the multiplication of `A(1)_* ⊗ 𝔽₂[v₀, v₁]` restricted to the kernels of `1 ⊗ δ` (`δ` is a
derivation and the `v`-degree is additive).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §3.2, unnumbered (equations
(3.3)-(3.4), p. 130).
Catalogue: ht-con-the-pairing-of-adams-covers-ku-sigma-ku-sigma-ku-sigma-sigma. -/
def syzygyPairing (σ σ' : ℕ) :
    aOneSyzygy σ →ₗ[ZMod 2] aOneSyzygy σ' →ₗ[ZMod 2] aOneSyzygy (σ + σ') :=
  have hmul (x y : KoszulAlgebra 2) : koszulDifferential 2 (x * y) =
      x * koszulDifferential 2 y + y * koszulDifferential 2 x := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul]
    show Ideal.Quotient.mk _ (mkDerivation (ZMod 2) _ (p * q)) = _
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]; rfl
  have hmem (x y : KoszulAlgebra 2) (hx : x ∈ aOneSyzygy σ) (hy : y ∈ aOneSyzygy σ') :
      x * y ∈ aOneSyzygy (σ + σ') := by
    obtain ⟨⟨p, hp, rfl⟩, hx⟩ := hx
    obtain ⟨⟨q, hq, rfl⟩, hy⟩ := hy
    refine ⟨⟨p * q, IsWeightedHomogeneous.mul hp hq,
      map_mul (Ideal.Quotient.mkₐ (ZMod 2) (koszulIdeal 2)) p q⟩, ?_⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker] at hx hy ⊢
    rw [hmul, hx, hy, mul_zero, mul_zero, add_zero]
  LinearMap.mk₂ (ZMod 2) (fun x y ↦ ⟨x * y, hmem x y x.2 y.2⟩)
    (fun _ _ _ ↦ Subtype.ext (add_mul _ _ _)) (fun _ _ _ ↦ Subtype.ext (smul_mul_assoc _ _ _))
    (fun _ _ _ ↦ Subtype.ext (mul_add _ _ _)) (fun _ _ _ ↦ Subtype.ext (mul_smul_comm _ _ _))

/-- The generators of `A(1)_* ⊗ 𝔽₂[v₀, v₁] = K(2)`: `Sum.inl 0 = ξ₁`, `Sum.inl 1 = ξ̄₂`,
`Sum.inr i = vᵢ`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Definition 3.17.
Catalogue: ht-def-the-comparison-map-phi-r-bar-direct-sum-of-syzygies-and-phi. -/
def aOneGen (i : Fin 2 ⊕ Fin 2) : KoszulAlgebra 2 := Ideal.Quotient.mk _ (X i)

/-- The comparison algebra map `φ : R̄_* → A(1)_* ⊗ 𝔽₂[v₀, v₁]`, `φ(x₄) = v₀`,
`φ(x₆) = ξ₁²v₀ + v₁`, `φ(x₇) = ξ̄₂v₀ + ξ₁v₁` (it kills `x₇⁴` as `ξ₁⁴ = ξ̄₂² = 0`).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Definition 3.17.
Catalogue: ht-def-the-comparison-map-phi-r-bar-direct-sum-of-syzygies-and-phi. -/
def phi : RBar →ₐ[ZMod 2] KoszulAlgebra 2 :=
  Ideal.Quotient.liftₐ barIdeal (aeval ![aOneGen (.inr 0),
    aOneGen (.inl 0) ^ 2 * aOneGen (.inr 0) + aOneGen (.inr 1),
    aOneGen (.inl 1) * aOneGen (.inr 0) + aOneGen (.inl 0) * aOneGen (.inr 1)]) fun a ha ↦ by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    have h2 : (2 : KoszulAlgebra 2) = 0 := by
      rw [← map_ofNat (algebraMap (ZMod 2) (KoszulAlgebra 2)) 2,
        show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero]
    have he0 : aOneGen (.inl 0) ^ 4 = 0 := by
      rw [aOneGen, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_insert _ _)
    have he1 : aOneGen (.inl 1) ^ 2 = 0 := by
      rw [aOneGen, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    have key (u w : KoszulAlgebra 2) : (u + w) ^ 4 = u ^ 4 + w ^ 4 := by
      linear_combination (2 * u ^ 3 * w + 3 * u ^ 2 * w ^ 2 + 2 * u * w ^ 3) * h2
    rw [map_mul, map_pow, aeval_X]
    refine (congrArg (_ * ·) ?_).trans (mul_zero _)
    show (aOneGen (.inl 1) * aOneGen (.inr 0) + aOneGen (.inl 0) * aOneGen (.inr 1)) ^ 4 = 0
    rw [key, mul_pow, mul_pow, he0, show aOneGen (.inl 1) ^ 4 = (aOneGen (.inl 1) ^ 2) ^ 2 by ring,
      he1]
    ring

/-- `φ^σ : R̄^σ → Σ^{3σ}Ω^σ_{A(1)_*}(E(ξ₁²))`, the restriction of `φ` to degree `σ`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Definition 3.17.
Catalogue: ht-def-the-comparison-map-phi-r-bar-direct-sum-of-syzygies-and-phi. -/
def phiPiece (σ : ℕ) : barPiece σ →ₗ[ZMod 2] KoszulAlgebra 2 :=
  phi.toLinearMap ∘ₗ (barPiece σ).subtype

/-- `cok(φ^σ)`: the image of `Ω^σ_{A(1)_*}(E(ξ₁²))` in `K(2)/im(φ^σ)`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Definition 3.17.
Catalogue: ht-def-the-comparison-map-phi-r-bar-direct-sum-of-syzygies-and-phi. -/
def cokernelPhi (σ : ℕ) : Submodule (ZMod 2) (KoszulAlgebra 2 ⧸ LinearMap.range (phiPiece σ)) :=
  (aOneSyzygy σ).map (LinearMap.range (phiPiece σ)).mkQ

/-- `ψ^σ : Σ^{3σ}Ω^σ_{A(1)_*}(E(ξ₁²)) → cok(φ^σ)`, the projection.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Definition 3.17.
Catalogue: ht-def-the-comparison-map-phi-r-bar-direct-sum-of-syzygies-and-phi. -/
def psi (σ : ℕ) : aOneSyzygy σ →ₗ[ZMod 2] cokernelPhi σ :=
  (LinearMap.range (phiPiece σ)).mkQ.restrict fun _ hx ↦ Submodule.mem_map_of_mem hx

variable [Coalgebra (ZMod 2) (DualTwo.FiniteDual 1)]

/-- Resolved `A(1)_*`-comodule structures on `Ω^σ` and `cok(φ^σ)` with a comodule chain map
lifting `ψ^σ` (from which `ψ^σ_*` on Ext is formed).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Definition 3.23.
Catalogue: ht-def-the-ko-module-g. -/
structure PsiLift (σ : ℕ) where
  /-- The comodule `Ω^σ`, coaction that of `K(2)`. -/
  omega : AOneComodule (aOneSyzygy σ) LinearMap.id aOneCoaction.toLinearMap
  /-- The comodule `cok(φ^σ)`, coaction induced from `K(2)`. -/
  cok : AOneComodule (cokernelPhi σ) (LinearMap.range (phiPiece σ)).mkQ aOneCoaction.toLinearMap
  /-- The chain map of resolutions. -/
  lift : omega.resolution.X ⟶ cok.resolution.X
  /-- Each component of `lift` is a map of `A(1)_*`-comodules. -/
  lift_hom : ∀ s, (lift.f s).hom ∈ (omega.resolution.comod s).hom (cok.resolution.comod s)
  /-- In degree `0`, `lift` restricts to `ψ^σ` along the coaugmentations. -/
  lift_ι : (lift.f 0).hom ∘ₗ omega.resolution.ι = cok.resolution.ι ∘ₗ psi σ

/-- `G^σ_{s,*} = ker(ψ^σ_* : Ext^s(𝔽₂, Σ^{3σ}Ω^σ) → Ext^s(𝔽₂, cok(φ^σ)))` inside
`ku_σ^{s,*} = Ext^s_{A(1)_*}(𝔽₂, Ω^σ_{A(1)_*}(E(ξ₁²)))`. The source takes `σ ≥ 2`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Definition 3.23.
Catalogue: ht-def-the-ko-module-g. -/
def koModuleG {σ : ℕ} (P : PsiLift σ) (s : ℕ) :
    Submodule (ZMod 2) ((LeftComodule.trivial (ZMod 2) P.omega.unit).Ext P.omega.resolution s) :=
  LinearMap.ker (LeftComodule.extMap _ P.lift P.lift_hom s).hom

/-- A comodule chain map `phiLift` of injective resolutions lifting `φ^σ : R̄^σ → Ω^σ`, for
resolved `A(1)_*`-comodule structures `D` on the `R̄^τ` and `P` on `Ω^σ`: the datum from which
`φ^σ_* : Ext^s(𝔽₂, R̄^σ) → Ext^s(𝔽₂, Ω^σ)` is formed.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §3.4, unnumbered (opening paragraph).
Catalogue: ht-not-notation-x-4-for-classes-in-the-davis-mahowald-e1-term-1. -/
structure PhiLift {σ : ℕ} (D : ∀ τ, AOneComodule (barPiece τ)
    (Ideal.Quotient.mkₐ (ZMod 2) barIdeal).toLinearMap coactOne.toLinearMap) (P : PsiLift σ) where
  /-- The chain map of resolutions. -/
  phiLift : (D σ).resolution.X ⟶ P.omega.resolution.X
  /-- Each component of `phiLift` is a map of `A(1)_*`-comodules. -/
  phiLift_hom : ∀ s,
    (phiLift.f s).hom ∈ ((D σ).resolution.comod s).hom (P.omega.resolution.comod s)
  /-- In degree `0`, `phiLift` restricts to `φ^σ` along the coaugmentations. -/
  phiLift_ι : ∀ x, ∃ hx : phiPiece σ x ∈ aOneSyzygy σ,
    (phiLift.f 0).hom ((D σ).resolution.ι x) = P.omega.resolution.ι ⟨phiPiece σ x, hx⟩

/-- `φ^σ_* : Ē₁^{σ,s+σ} = Ext^s(𝔽₂, R̄^σ) → ku_σ^{s,*} = Ext^s(𝔽₂, Ω^σ)`, induced by a lift of
`φ^σ` to resolutions.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §3.4, unnumbered (opening paragraph).
Catalogue: ht-not-notation-x-4-for-classes-in-the-davis-mahowald-e1-term-1. -/
def PhiLift.phiExt {σ : ℕ} {D : ∀ τ, AOneComodule (barPiece τ)
    (Ideal.Quotient.mkₐ (ZMod 2) barIdeal).toLinearMap coactOne.toLinearMap} {P : PsiLift σ}
    (Φ : PhiLift D P) (s : ℕ) :
    (LeftComodule.trivial (ZMod 2) P.omega.unit).Ext (D σ).resolution s ⟶
      (LeftComodule.trivial (ZMod 2) P.omega.unit).Ext P.omega.resolution s :=
  LeftComodule.extMap _ Φ.phiLift Φ.phiLift_hom s

/-- The notation `a x₄^σ`: a class `b ∈ Ē₁^{σ,s+σ} = Ext^s(𝔽₂, R̄^σ)` is written `a x₄^σ` for
`a ∈ ku_σ^{s,*}` when `φ^σ_* b = a`. The source uses it for `a ∈ G^σ_s`, where `b` exists and is
unique because `φ^σ_*` is an isomorphism onto `G^σ` (Lemma 3.24, Proposition 3.26).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §3.4, unnumbered (opening paragraph).
Catalogue: ht-not-notation-x-4-for-classes-in-the-davis-mahowald-e1-term-1. -/
def XFour {σ : ℕ} {D : ∀ τ, AOneComodule (barPiece τ)
    (Ideal.Quotient.mkₐ (ZMod 2) barIdeal).toLinearMap coactOne.toLinearMap} {P : PsiLift σ}
    (Φ : PhiLift D P) (s : ℕ)
    (a : (LeftComodule.trivial (ZMod 2) P.omega.unit).Ext P.omega.resolution s)
    (b : (LeftComodule.trivial (ZMod 2) P.omega.unit).Ext (D σ).resolution s) : Prop :=
  (Φ.phiExt s).hom b = a

/-- The splitting (3.5) at the comodule level: `⊕ₖ R̄_*{x₇^{4k}} → R_*`, `r x₇^{4k} ↦ S(r)x₇^{4k}`,
whose degree-`σ` part `⊕ₖ R̄^{σ-4k} → R^σ` induces `E₁^σ ≅ ⊕ₖ Ē₁^{σ-4k}{x₇^{4k}}` on Ext.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §3.4, formula (3.5).
Catalogue: ht-con-the-s-induced-splitting-of-e1. -/
def e1Splitting : (ℕ →₀ RBar) →ₗ[ZMod 2] RStar :=
  Finsupp.lsum (ZMod 2) fun k ↦ LinearMap.mulRight (ZMod 2) ((X 2 : RStar) ^ (4 * k)) ∘ₗ sectionMap

/-- `R_*/(x₈⁷) = R_*/(x₇⁸)`, whose degree-`σ` part `barBarPiece σ` gives `Ē̄₁^σ = E₁^σ/(x₈⁷)`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §3.4, unnumbered paragraph and
formula (3.6).
Catalogue: ht-con-x87-periodicity-and-the-long-exact-sequence-3-6-for-the-davi. -/
abbrev RBarBar : Type := RStar ⧸ Ideal.span {(X 2 : RStar) ^ 8}

/-- The degree-`σ` part of `R_*/(x₇⁸)`, the image of `R^σ`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §3.4, unnumbered paragraph and
formula (3.6).
Catalogue: ht-con-x87-periodicity-and-the-long-exact-sequence-3-6-for-the-davi. -/
def barBarPiece (σ : ℕ) : Submodule (ZMod 2) RBarBar :=
  (piece σ).map (Ideal.Quotient.mkₐ (ZMod 2) (Ideal.span {(X 2 : RStar) ^ 8})).toLinearMap

/-- `R̄_* ⊕ R̄_*{x₇⁴} → R_*/(x₇⁸)`, `(a, b) ↦ S(a) + S(b)x₇⁴`: its first component is `S` of the
sequence `0 → Ē₁ → Ē̄₁ → Ē₁{x₄⁷} → 0`, the second projection of its inverse the third map.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §3.4, unnumbered paragraph and
formula (3.6).
Catalogue: ht-con-x87-periodicity-and-the-long-exact-sequence-3-6-for-the-davi. -/
def barBarSplitting : RBar × RBar →ₗ[ZMod 2] RBarBar :=
  (Ideal.Quotient.mkₐ (ZMod 2) (Ideal.span {(X 2 : RStar) ^ 8})).toLinearMap ∘ₗ
    sectionMap.coprod (LinearMap.mulRight (ZMod 2) ((X 2 : RStar) ^ 4) ∘ₗ sectionMap)

/-- `Ē̄₁^{σ,s} = Ext^{s-σ}_{A(1)_*}(𝔽₂, (R_*/(x₇⁸))^σ)` (zero for `s < σ`).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §3.4, unnumbered paragraph and
formula (3.6).
Catalogue: ht-con-x87-periodicity-and-the-long-exact-sequence-3-6-for-the-davi. -/
def e1BarBar (D : ∀ σ, AOneComodule (barBarPiece σ)
    (Ideal.Quotient.mkₐ (ZMod 2) (Ideal.span {(X 2 : RStar) ^ 8})).toLinearMap
      coactOne.toLinearMap) (σ s : ℕ) :
    ModuleCat (ZMod 2) :=
  if σ ≤ s then (LeftComodule.trivial (ZMod 2) (D σ).unit).Ext (D σ).resolution (s - σ)
  else ModuleCat.of (ZMod 2) PUnit.{1}

end SteenrodAlgebra.DavisMahowald

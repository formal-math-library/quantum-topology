import Canon.AlgebraicGeometry.Sites.Syntomic
import Canon.Lemmas.ComplementaryLemmas.SynEtDifferentials.Example
import Canon.Lemmas.ComplementaryLemmas.SynEtDifferentials.Sheaf
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.PolynomialAlgebra

universe u

open CategoryTheory Opposite AlgebraicGeometry

set_option backward.isDefEq.respectTransparency.types false

/-- `ℤ → 𝔽₂` is not syntomic: it is of finite presentation with local complete intersection
fibres, but not flat (`2` kills `𝔽₂`). Checks `nt-def-syntomic-tale-morphism`. -/
theorem Algebra.not_isSyntomic_int_zmod_two : ¬ Algebra.IsSyntomic ℤ (ZMod 2) := by
  intro h
  have := h.flat
  have hreg : IsSMulRegular (ZMod 2) (2 : ℤ) :=
    Module.Flat.isSMulRegular_of_isRegular (IsRegular.of_ne_zero two_ne_zero)
  have h10 : (1 : ZMod 2) = 0 := hreg (by decide)
  exact one_ne_zero h10

/-- Over a base on which `p = 0` (an `𝔽_p`-scheme), inverting `p` leaves the empty scheme, so every
syntomic morphism is syntomic-étale. Checks `nt-def-syntomic-tale-morphism`. -/
theorem AlgebraicGeometry.syntomicEtale_of_natCast_eq_zero {X Y : Scheme.{u}} (p : ℕ)
    (f : X ⟶ Y) [Syntomic f] (hp : (p : Γ(Y, ⊤)) = 0) : SyntomicEtale p f where
  etale_restrict := by
    rw [hp, Scheme.basicOpen_zero]
    have : IsEmpty (f ⁻¹ᵁ (⊥ : Y.Opens)).toScheme := ⟨fun x ↦ by
      have hx := Set.mem_range_self (f := (f ⁻¹ᵁ (⊥ : Y.Opens)).ι) x
      rw [Scheme.Opens.range_ι] at hx
      simp at hx⟩
    infer_instance

/-- When `p = 1` nothing is inverted, and a syntomic-étale morphism is étale.
Checks `nt-def-syntomic-tale-morphism`. -/
theorem AlgebraicGeometry.SyntomicEtale.etale_of_one {X Y : Scheme.{u}} (f : X ⟶ Y)
    [h : SyntomicEtale 1 f] : Etale f := by
  have h' := h.etale_restrict
  rw [Nat.cast_one, Scheme.basicOpen_one] at h'
  exact (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @Etale) (f := f)
    (fun _ : Unit ↦ (⊤ : Y.Opens)) (by simp)).2 fun _ ↦ h'

/-- A `k`-algebra isomorphic to `k[x₁,…,xₙ]` and of Krull dimension `n` is a local complete
intersection (one chart `D(1)`, no equations). Checks `nt-def-syntomic-tale-morphism`. -/
theorem Algebra.IsLocalCompleteIntersection.of_algEquiv_mvPolynomial {k S : Type*} [Field k]
    [CommRing S] [Algebra k S] (n : ℕ) (e : MvPolynomial (Fin n) k ≃ₐ[k] S)
    (hdim : ringKrullDim S = n) : Algebra.IsLocalCompleteIntersection k S := by
  refine ⟨{1}, by simp, fun g hg ↦ ?_⟩
  rw [Set.mem_singleton_iff] at hg
  subst hg
  let eL : S ≃ₐ[k] Localization.Away (1 : S) :=
    (IsLocalization.atUnits S (Submonoid.powers (1 : S)) (S := Localization.Away (1 : S))
      (by simp [Submonoid.powers_one])).restrictScalars k
  have hspan : Ideal.span (Set.range (Fin.elim0 : Fin 0 → MvPolynomial (Fin n) k)) = ⊥ := by
    simp
  refine ⟨n, 0, Fin.elim0, ⟨?_⟩, Nat.zero_le _, ?_⟩
  · exact ((Ideal.quotientEquivAlgOfEq k hspan).trans (AlgEquiv.quotientBot k _)).trans
      (e.trans eL)
  · rw [← ringKrullDim_eq_of_ringEquiv eL.toRingEquiv, hdim]
    simp

/-- The polynomial ring `R[X]` is syntomic over any commutative ring `R`: it is free, of finite
presentation, and each fibre `κ(𝔭)[X]` has dimension `1`.
Checks `nt-def-syntomic-tale-morphism`. -/
theorem Algebra.IsSyntomic.polynomial (R : Type*) [CommRing R] :
    Algebra.IsSyntomic R (Polynomial R) where
  flat := inferInstance
  finitePresentation := inferInstance
  isLocalCompleteIntersection_fiber p _ := by
    refine Algebra.IsLocalCompleteIntersection.of_algEquiv_mvPolynomial 1
      ((MvPolynomial.uniqueAlgEquiv (R := p.ResidueField) (Fin 1)).trans
        (polyEquivTensor' R p.ResidueField)) ?_
    rw [← ringKrullDim_eq_of_ringEquiv (polyEquivTensor' R p.ResidueField).toRingEquiv,
      Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
    rfl

/-- The affine line: `ℤ → ℤ[X]` is syntomic (flat, finitely presented, fibres `𝔽_p[X]`, `ℚ[X]`).
Catalogue: nt-def-syntomic-tale-morphism. -/
theorem Algebra.isSyntomic_int_polynomial : Algebra.IsSyntomic ℤ (Polynomial ℤ) :=
  Algebra.IsSyntomic.polynomial ℤ

/-- An algebra whose structure map is bijective is syntomic: each fibre is the residue field.
Checks `nt-def-syntomic-tale-morphism`. -/
theorem Algebra.IsSyntomic.of_bijective {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (h : Function.Bijective (algebraMap R S)) : Algebra.IsSyntomic R S := by
  let e : R ≃ₐ[R] S := AlgEquiv.ofBijective (Algebra.ofId R S) h
  refine ⟨Module.Flat.of_linearEquiv e.symm.toLinearEquiv, Algebra.FinitePresentation.equiv e,
    fun p _ ↦ ?_⟩
  let eF : p.ResidueField ≃ₐ[p.ResidueField] p.Fiber S :=
    (Algebra.TensorProduct.rid R p.ResidueField p.ResidueField).symm.trans
      (Algebra.TensorProduct.congr AlgEquiv.refl e)
  refine Algebra.IsLocalCompleteIntersection.of_algEquiv_mvPolynomial 0
    ((MvPolynomial.isEmptyAlgEquiv p.ResidueField (Fin 0)).trans eF) ?_
  rw [← ringKrullDim_eq_of_ringEquiv eF.toRingEquiv, ringKrullDim_eq_zero_of_field]
  rfl

/-- An open immersion is syntomic: on an affine open `U ⊆ X` it is the isomorphism
`Γ(Y, f(U)) ≅ Γ(X, U)`. Checks `nt-def-syntomic-tale-morphism`. -/
theorem AlgebraicGeometry.Syntomic.of_isOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] : Syntomic f := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨U, hU, hxU, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ (⊤ : X.Opens) from trivial)
  let U' : X.affineOpens := ⟨U, hU⟩
  let V : Y.affineOpens := ⟨f ''ᵁ U, hU.image_of_isOpenImmersion f⟩
  refine ⟨V, U', hxU, (f.preimage_image_eq U).ge, ?_⟩
  let := (f.appLE V.1 U'.1 (f.preimage_image_eq U).ge).hom.toAlgebra
  refine Algebra.IsSyntomic.of_bijective ?_
  rw [← f.appIso_hom' U]
  exact ConcreteCategory.bijective_of_isIso (f.appIso U).hom

/-- An open immersion is syntomic-étale for every `p`. Checks `nt-def-syntomic-tale-morphism`. -/
theorem AlgebraicGeometry.SyntomicEtale.of_isOpenImmersion {X Y : Scheme.{u}} (p : ℕ)
    (f : X ⟶ Y) [IsOpenImmersion f] : SyntomicEtale p f where
  toSyntomic := Syntomic.of_isOpenImmersion f
  etale_restrict := inferInstance

/-- The open immersion `Spec ℤ[1/2] ⟶ Spec ℤ` of the locus `D(2)` where `2` is inverted. -/
noncomputable abbrev AlgebraicGeometry.specIntInvTwo :
    Spec (.of (Localization.Away (2 : ℤ))) ⟶ Spec (.of ℤ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℤ (Localization.Away (2 : ℤ))))

instance : IsOpenImmersion specIntInvTwo := IsOpenImmersion.of_isLocalization (2 : ℤ)

/-- `Spec ℤ[1/2] ⟶ Spec ℤ` is syntomic. Catalogue: nt-def-syntomic-tale-morphism. -/
theorem AlgebraicGeometry.syntomic_specIntInvTwo : Syntomic specIntInvTwo :=
  Syntomic.of_isOpenImmersion _

/-- `Spec ℤ[1/2] ⟶ Spec ℤ` is syntomic-étale for `p = 2`: an object of `(Spec ℤ)_{syn-ét}`.
Catalogue: nt-def-syntomic-tale-morphism. -/
theorem AlgebraicGeometry.syntomicEtale_two_specIntInvTwo : SyntomicEtale 2 specIntInvTwo :=
  SyntomicEtale.of_isOpenImmersion 2 _

/-- A jointly surjective family of `X`-morphisms `Vᵢ ⟶ U` of `X_{syn-ét}` whose underlying maps are
syntomic-étale generates a covering sieve of `U`. Checks `nt-def-syntomic-tale-morphism`. -/
theorem AlgebraicGeometry.Scheme.generate_ofArrows_mem_synEtTopology {X : Scheme.{u}} {p : ℕ}
    (U : X.SynEt p) {ι : Type u} (V : ι → X.SynEt p) (g : ∀ i, V i ⟶ U)
    (hs : ∀ x : U.left, ∃ i y, (g i).left y = x) (he : ∀ i, SyntomicEtale p (g i).left) :
    Sieve.generate (Presieve.ofArrows V g) ∈ X.synEtTopology p U := by
  refine Precoverage.generate_mem_toGrothendieck ?_
  rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows, Scheme.ofArrows_mem_precoverage_iff]
  exact ⟨fun x ↦ (hs x).imp fun _ ⟨y, hy⟩ ↦ ⟨y, hy⟩, he⟩

/-- Every sieve, the empty one included, covers an object of `X_{syn-ét}` whose underlying scheme
is empty (it is covered by the empty family). Checks `nt-def-syntomic-tale-morphism`. -/
theorem AlgebraicGeometry.Scheme.mem_synEtTopology_of_isEmpty {X : Scheme.{u}} {p : ℕ}
    (U : X.SynEt p) [IsEmpty U.left] (S : Sieve U) : S ∈ X.synEtTopology p U := by
  refine (X.synEtTopology p).superset_covering ?_ (generate_ofArrows_mem_synEtTopology U
    (ι := PEmpty) PEmpty.elim (fun i ↦ i.elim) (fun x ↦ isEmptyElim x) (fun i ↦ i.elim))
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨i⟩
  exact i.elim

/-- The chart map sends `d b` to `d` of the pullback of `b`.
Checks `nt-con-sheaf-of-relative-k-hler-differentials-t-x-on-the-syntomic-t`. -/
theorem AlgebraicGeometry.Scheme.Hom.kaehlerChartMap_d {U U' X : Scheme.{u}} (f : U ⟶ X)
    (g : U' ⟶ U) (f' : U' ⟶ X) (hg : g ≫ f = f') (c : f.KaehlerChart) (c' : f'.KaehlerChart)
    (hV : c'.1.1.1 ≤ g ⁻¹ᵁ c.1.1.1) (hW : c'.1.2.1 ≤ c.1.2.1) (b : Γ(U, c.1.1.1)) :
    f.kaehlerChartMap g f' hg c c' hV hW (CommRingCat.KaehlerDifferential.d b) =
      CommRingCat.KaehlerDifferential.d (g.appLE _ _ hV b) :=
  CommRingCat.KaehlerDifferential.map_d _ b

/-- The chart map of the identity on a chart is the identity.
Checks `nt-con-sheaf-of-relative-k-hler-differentials-t-x-on-the-syntomic-t`. -/
theorem AlgebraicGeometry.Scheme.Hom.kaehlerChartMap_id {U X : Scheme.{u}} (f : U ⟶ X)
    (c : f.KaehlerChart) (hV : c.1.1.1 ≤ (𝟙 U : U ⟶ U) ⁻¹ᵁ c.1.1.1) (ω : f.kaehlerAt c) :
    f.kaehlerChartMap (𝟙 U) f (Category.id_comp f) c c hV le_rfl ω = ω := by
  have hφ : ∀ b, (𝟙 U : U ⟶ U).appLE c.1.1.1 c.1.1.1 hV b = b := fun b ↦ by
    simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
    change (U.presheaf.map (𝟙 (op c.1.1.1))).hom b = b
    simp only [CategoryTheory.Functor.map_id, CommRingCat.hom_id, RingHom.id_apply]
  let β : f.kaehlerAt c ⟶
      (ModuleCat.restrictScalars ((𝟙 U : U ⟶ U).appLE _ _ hV).hom).obj (f.kaehlerAt c) :=
    ModuleCat.ofHom (Y := (ModuleCat.restrictScalars ((𝟙 U : U ⟶ U).appLE _ _ hV).hom).obj
      (f.kaehlerAt c))
      { toFun := id
        map_add' _ _ := rfl
        map_smul' r x := by
          change (r • x : f.kaehlerAt c) = ((𝟙 U : U ⟶ U).appLE _ _ hV r • x : f.kaehlerAt c)
          rw [hφ] }
  have h : f.kaehlerChartMap (𝟙 U) f (Category.id_comp f) c c hV le_rfl = β := by
    ext b
    rw [kaehlerChartMap_d, hφ]
    rfl
  rw [h]
  rfl

/-- `Γ(U, O_U)` acts on `Γ(U, Ω¹_{U/X})` chart by chart, through the restriction to `O(V)`.
A definitional restatement of the action (proved by `rfl`). -/
theorem AlgebraicGeometry.Scheme.Hom.relativeDifferentials_smul_apply {U X : Scheme.{u}}
    (f : U ⟶ X) (r : Γ(U, ⊤)) (ω : f.relativeDifferentials) (c : f.KaehlerChart) :
    ((r • ω : f.relativeDifferentials) : ∀ c, f.kaehlerAtTop c) c =
      ((U.presheaf.map (homOfLE (le_top : c.1.1.1 ≤ ⊤)).op).hom r : Γ(U, c.1.1.1)) •
        (show f.kaehlerAt c from ω.1 c) :=
  rfl

/-- The Leibniz rule `d(ab) = a db + b da` for the differential of `Ω¹_{U/X}`.
Checks `nt-con-sheaf-of-relative-k-hler-differentials-t-x-on-the-syntomic-t`. -/
theorem AlgebraicGeometry.Scheme.Hom.relativeD_mul {U X : Scheme.{u}} (f : U ⟶ X)
    (a b : Γ(U, ⊤)) : f.relativeD (a * b) = a • f.relativeD b + b • f.relativeD a := by
  funext c
  let ρ := U.presheaf.map (homOfLE (le_top : c.1.1.1 ≤ ⊤)).op
  change CommRingCat.KaehlerDifferential.d (ρ (a * b)) =
    ρ a • CommRingCat.KaehlerDifferential.d (ρ b) + ρ b • CommRingCat.KaehlerDifferential.d (ρ a)
  rw [map_mul]
  exact ModuleCat.Derivation.d_mul _ _ _

/-- The differential of `Ω¹_{U/X}` is relative to `X`: it kills the functions pulled back from
`X`. Checks `nt-con-sheaf-of-relative-k-hler-differentials-t-x-on-the-syntomic-t`. -/
theorem AlgebraicGeometry.Scheme.Hom.relativeD_appTop {U X : Scheme.{u}} (f : U ⟶ X)
    (a : Γ(X, ⊤)) : f.relativeD (f.appTop a) = 0 := by
  funext c
  change CommRingCat.KaehlerDifferential.d (U.presheaf.map (homOfLE le_top).op (f.appTop a)) = 0
  have h : f.appTop ≫ U.presheaf.map (homOfLE (le_top : c.1.1.1 ≤ ⊤)).op =
      X.presheaf.map (homOfLE (le_top : c.1.2.1 ≤ ⊤)).op ≫ f.appLE c.1.2.1 c.1.1.1 c.2 := by
    rw [Scheme.Hom.map_appLE]
    rfl
  rw [← CommRingCat.comp_apply, h, CommRingCat.comp_apply]
  exact ModuleCat.Derivation.d_map _ _

/-- The differential of `Ω¹_{U/X}` is linear over the functions pulled back from `X`:
`d(f^* a · b) = f^* a · db`. Checks
`nt-con-sheaf-of-relative-k-hler-differentials-t-x-on-the-syntomic-t`. -/
theorem AlgebraicGeometry.Scheme.Hom.relativeD_appTop_mul {U X : Scheme.{u}} (f : U ⟶ X)
    (a : Γ(X, ⊤)) (b : Γ(U, ⊤)) : f.relativeD (f.appTop a * b) = f.appTop a • f.relativeD b := by
  rw [relativeD_mul, relativeD_appTop, smul_zero, add_zero]

/-- If `f : U ⟶ X` is formally unramified (for instance étale, or an open immersion), then
`Γ(U, Ω¹_{U/X}) = 0`.
Checks `nt-con-sheaf-of-relative-k-hler-differentials-t-x-on-the-syntomic-t`. -/
theorem AlgebraicGeometry.Scheme.Hom.relativeDifferentials_eq_bot_of_formallyUnramified
    {U X : Scheme.{u}} (f : U ⟶ X) [hf : FormallyUnramified f] : f.relativeDifferentials = ⊥ := by
  rw [eq_bot_iff]
  intro ω _
  rw [Submodule.mem_bot]
  funext c
  have hc := HasRingHomProperty.appLE @FormallyUnramified f hf c.1.2 c.1.1 c.2
  let := (f.appLE c.1.2.1 c.1.1.1 c.2).hom.toAlgebra
  have : Algebra.FormallyUnramified Γ(X, c.1.2.1) Γ(U, c.1.1.1) := hc
  exact Subsingleton.elim (α := Ω[Γ(U, c.1.1.1)⁄Γ(X, c.1.2.1)]) _ _

/-- For `U` and `X` affine, a section of `Ω¹_{U/X}` is determined by its component on the chart
`(U, X)`, i.e. by an element of `Ω_{Γ(U)/Γ(X)}`.
Checks `nt-con-sheaf-of-relative-k-hler-differentials-t-x-on-the-syntomic-t`. -/
theorem AlgebraicGeometry.Scheme.Hom.relativeDifferentials_ext_of_isAffine {U X : Scheme.{u}}
    (f : U ⟶ X) [IsAffine U] [IsAffine X] {ω ω' : ∀ c : f.KaehlerChart, f.kaehlerAtTop c}
    (hω : ω ∈ f.relativeDifferentials) (hω' : ω' ∈ f.relativeDifferentials)
    (h : ω ⟨(⟨⊤, isAffineOpen_top U⟩, ⟨⊤, isAffineOpen_top X⟩), by simp⟩ =
      ω' ⟨(⟨⊤, isAffineOpen_top U⟩, ⟨⊤, isAffineOpen_top X⟩), by simp⟩) : ω = ω' := by
  have h₁ : ∀ (c c' : f.KaehlerChart) (hV : c'.1.1.1 ≤ c.1.1.1) (hW : c'.1.2.1 ≤ c.1.2.1),
      ω c' = f.kaehlerRestrict c c' hV hW (ω c) := hω
  have h₂ : ∀ (c c' : f.KaehlerChart) (hV : c'.1.1.1 ≤ c.1.1.1) (hW : c'.1.2.1 ≤ c.1.2.1),
      ω' c' = f.kaehlerRestrict c c' hV hW (ω' c) := hω'
  set t : f.KaehlerChart := ⟨(⟨⊤, isAffineOpen_top U⟩, ⟨⊤, isAffineOpen_top X⟩), by simp⟩
  funext c
  rw [h₁ t c le_top le_top, h₂ t c le_top le_top, h]

namespace ComplementaryLemmas

variable {X : Scheme.{u}} {p : ℕ}

/-- The sheaf of relative differentials exists on the syntomic-étale site of every scheme. -/
theorem nonempty_synEtDifferentials (X : Scheme.{u}) (p : ℕ) :
    Nonempty (X.SynEtDifferentials p) := by
  obtain ⟨M, φ, hM, h₁, h₂, h₃⟩ := SynEtDifferentials.exists_sheaf X p
  refine ⟨⟨M, hM, φ, fun {U V} g ω ω' h ↦ ?_, fun {U} ω h ↦ ?_, fun {U} m ↦ h₃ U m⟩⟩
  · rw [SynEtDifferentials.eq_pullback _ (MorphismProperty.Over.w g) ω ω' h, h₁]
  · obtain ⟨S, hS, H⟩ := h₂ U ω h
    refine ⟨S, hS, fun V g hg c c' hV hW ↦ ?_⟩
    rw [← SynEtDifferentials.pullback_apply, H V g hg]

/-- The maps from `Γ(U, Ω¹_{U/X})` to a sheaf of relative differentials, as a map of presheaves. -/
noncomputable def toSheafHom (Ω : X.SynEtDifferentials p) :
    SynEtDifferentials.presheaf X p ⟶ Ω.presheaf where
  app U := ModuleCat.ofHom (Ω.toSheaf U.unop)
  naturality {U V} g := by
    ext ω
    exact Ω.toSheaf_eq_map g.unop ω _ (SynEtDifferentials.pullback_apply _ _ ω)

/-- The map from the forms to the sheaf is locally injective. -/
theorem isLocallyInjective_toSheafHom (Ω : X.SynEtDifferentials p) :
    Presheaf.IsLocallyInjective (X.synEtTopology p)
      ((PresheafOfModules.toPresheaf _).map (toSheafHom Ω)) where
  equalizerSieve_mem {U} ω ω' h := by
    have h₀ : Ω.toSheaf U.unop (show U.unop.hom.relativeDifferentials from ω - ω') = 0 :=
      (map_sub (Ω.toSheaf U.unop) ω ω').trans (sub_eq_zero.2 h)
    obtain ⟨S, hS, H⟩ := Ω.exists_isPullbackForm_zero _ h₀
    refine (X.synEtTopology p).superset_covering (fun V g hg ↦ ?_) hS
    have := SynEtDifferentials.eq_pullback _ (MorphismProperty.Over.w g) _ _ (H g hg)
    exact sub_eq_zero.1 ((map_sub (SynEtDifferentials.pullback g.left _) ω ω').symm.trans this.symm)

/-- The map from the forms to the sheaf is locally surjective. -/
theorem isLocallySurjective_toSheafHom (Ω : X.SynEtDifferentials p) :
    Presheaf.IsLocallySurjective (X.synEtTopology p)
      ((PresheafOfModules.toPresheaf _).map (toSheafHom Ω)) where
  imageSieve_mem {U} m := by
    obtain ⟨S, hS, H⟩ := Ω.exists_toSheaf_eq m
    exact (X.synEtTopology p).superset_covering (fun V g hg ↦ H g hg) hS

/-- Maps from the forms to a sheaf of modules factor uniquely through the sheaf of differentials. -/
theorem existsUnique_toSheafHom_comp (Ω : X.SynEtDifferentials p)
    (N : PresheafOfModules.{u} (X.synEtStructurePresheaf p ⋙ forget₂ CommRingCat RingCat))
    (hN : Presheaf.IsSheaf (X.synEtTopology p) N.presheaf)
    (ψ : SynEtDifferentials.presheaf X p ⟶ N) : ∃! f, toSheafHom Ω ≫ f = ψ :=
  have := isLocallyInjective_toSheafHom Ω
  have := isLocallySurjective_toSheafHom Ω
  (PresheafOfModules.homEquivOfIsLocallyBijective (f := toSheafHom Ω) hN).bijective.existsUnique ψ

/-- Two sheaves of relative differentials are isomorphic in exactly one way. -/
theorem existsUnique_iso_synEtDifferentials (Ω Ω' : X.SynEtDifferentials p) :
    ∃! e : Ω.presheaf ≅ Ω'.presheaf, toSheafHom Ω ≫ e.hom = toSheafHom Ω' := by
  obtain ⟨f, hf, hf'⟩ := existsUnique_toSheafHom_comp Ω _ Ω'.isSheaf (toSheafHom Ω')
  obtain ⟨g, hg, -⟩ := existsUnique_toSheafHom_comp Ω' _ Ω.isSheaf (toSheafHom Ω)
  have hfg := (existsUnique_toSheafHom_comp Ω _ Ω.isSheaf (toSheafHom Ω)).unique
    (y₁ := f ≫ g) (y₂ := 𝟙 _) (by rw [reassoc_of% hf, hg]) (Category.comp_id _)
  have hgf := (existsUnique_toSheafHom_comp Ω' _ Ω'.isSheaf (toSheafHom Ω')).unique
    (y₁ := g ≫ f) (y₂ := 𝟙 _) (by rw [reassoc_of% hg, hf]) (Category.comp_id _)
  exact ⟨⟨f, g, hfg, hgf⟩, hf, fun e he ↦ Iso.ext (hf' _ he)⟩

/-- The Leibniz rule for the image of the differential of `Ω¹_{U/X}` under a linear map. -/
theorem map_relativeD_mul {U : Scheme.{u}} (f : U ⟶ X) {M : Type u} [AddCommGroup M]
    [Module Γ(U, ⊤) M] (φ : f.relativeDifferentials →ₗ[Γ(U, ⊤)] M) (a b : Γ(U, ⊤)) :
    φ ⟨f.relativeD (a * b), f.relativeD_mem _⟩ =
      a • φ ⟨f.relativeD b, f.relativeD_mem b⟩ + b • φ ⟨f.relativeD a, f.relativeD_mem a⟩ := by
  rw [← map_smul, ← map_smul, ← map_add]
  exact congrArg φ (Subtype.ext (f.relativeD_mul a b))

/-- The Leibniz rule `d(ab) = a db + b da`. -/
theorem synEtDifferentials_d_mul (Ω : X.SynEtDifferentials p) (U : X.SynEt p)
    (a b : Γ(U.left, ⊤)) : Ω.d U (a * b) = a • Ω.d U b + b • Ω.d U a :=
  map_relativeD_mul (U := U.left) U.hom (Ω.toSheaf U) a b

/-- The differential is relative to `X`: it kills the functions that come from `X`. -/
theorem synEtDifferentials_d_appTop (Ω : X.SynEtDifferentials p) (U : X.SynEt p) (a : Γ(X, ⊤)) :
    Ω.d U (U.hom.appTop a) = 0 :=
  (congrArg (Ω.toSheaf U) (Subtype.ext (U.hom.relativeD_appTop a))).trans (map_zero _)

/-- If every form on every object is zero, so is the sheaf of relative differentials. -/
theorem synEtDifferentials_eq_zero_of_forall (Ω : X.SynEtDifferentials p)
    (h : ∀ (U : X.SynEt p) (ω : U.hom.relativeDifferentials), ω = 0) (U : X.SynEt p)
    (m : Ω.presheaf.obj (op U)) : m = 0 := by
  obtain ⟨S, hS, H⟩ := Ω.exists_toSheaf_eq m
  refine Ω.isSheaf.isSeparated _ S hS m 0 fun V g hg ↦ ?_
  obtain ⟨ω, hω⟩ := H g hg
  rw [h V ω, map_zero] at hω
  exact hω.symm.trans (map_zero (Ω.presheaf.map g.op).hom).symm

/-- For `p = 1` the objects of the site are étale over `X`, and the sheaf of relative differentials
is zero. -/
theorem synEtDifferentials_one_eq_zero (Ω : X.SynEtDifferentials 1) (U : X.SynEt 1)
    (m : Ω.presheaf.obj (op U)) : m = 0 := by
  refine synEtDifferentials_eq_zero_of_forall Ω (fun V ω ↦ ?_) U m
  have : SyntomicEtale 1 V.hom := V.prop
  have : Etale V.hom := SyntomicEtale.etale_of_one V.hom
  exact Subtype.ext ((Submodule.mem_bot _).1
    (V.hom.relativeDifferentials_eq_bot_of_formallyUnramified.le ω.2))

/-- The map from `Γ(U, Ω¹_{U/X})` to the sheaf sends the pullback of a form to its restriction. -/
theorem toSheaf_pullback (Ω : X.SynEtDifferentials p) {U V : X.SynEt p} (g : V ⟶ U)
    (ω : U.hom.relativeDifferentials) :
    Ω.toSheaf V (SynEtDifferentials.pullback g.left (MorphismProperty.Over.w g) ω) =
      (Ω.presheaf.map g.op).hom (Ω.toSheaf U ω) :=
  Ω.toSheaf_eq_map g ω _ (SynEtDifferentials.pullback_apply _ _ ω)

/-- In characteristic `p` the sheaf of relative differentials is zero: every form becomes zero on a
covering on which the functions in it have `p`-th roots. -/
theorem synEtDifferentials_eq_zero_of_natCast_eq_zero (hp : p ≠ 0) (h : (p : Γ(X, ⊤)) = 0)
    (Ω : X.SynEtDifferentials p) (U : X.SynEt p) (m : Ω.presheaf.obj (op U)) : m = 0 :=
  SynEtDifferentials.eq_zero_of_isSheaf hp h Ω.isSheaf Ω.toSheaf
    (fun _ _ g ω ↦ toSheaf_pullback Ω g ω) (fun _ m ↦ Ω.exists_toSheaf_eq m) U m

/-- If `p` is a non-zero-divisor on `X`, then `Γ(U, Ω¹_{U/X})` is contained in the sheaf. -/
theorem toSheaf_injective (hX : ∀ W : X.affineOpens, (p : Γ(X, W.1)) ∈ nonZeroDivisors Γ(X, W.1))
    (Ω : X.SynEtDifferentials p) (U : X.SynEt p) : Function.Injective (Ω.toSheaf U) := by
  refine (injective_iff_map_eq_zero _).2 fun ω h ↦ ?_
  obtain ⟨S, hS, H⟩ := Ω.exists_isPullbackForm_zero ω h
  exact SynEtDifferentials.eq_zero_of_mem_synEtTopology hX U ω hS fun V g hg ↦
    (SynEtDifferentials.eq_pullback _ (MorphismProperty.Over.w g) _ _ (H g hg)).symm

/-- Over the integers the sheaf of relative differentials is not zero, for every `p > 1`: the
differential of `x` on `Spec ℤ[x]/(xᵖ - p)` is not zero. -/
theorem exists_synEtDifferentials_d_ne_zero (hp : 1 < p)
    (Ω : (Spec (.of ℤ)).SynEtDifferentials p) :
    ∃ (U : (Spec (.of ℤ)).SynEt p) (a : Γ(U.left, ⊤)), Ω.d U a ≠ 0 := by
  obtain ⟨U, a, ha⟩ := SynEtDifferentials.exists_relativeD_ne_zero hp
  refine ⟨U, a, fun h ↦ ha ?_⟩
  have hp' : (p : ℤ) ∈ nonZeroDivisors ℤ :=
    mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast (by omega : p ≠ 0))
  exact congrArg Subtype.val (toSheaf_injective
    (SynEtDifferentials.natCast_mem_nonZeroDivisors_of_spec hp') Ω U (h.trans (map_zero _).symm))

/-- The differential commutes with restriction. -/
theorem synEtDifferentials_d_map (Ω : X.SynEtDifferentials p) {U V : X.SynEt p} (g : V ⟶ U)
    (a : Γ(U.left, ⊤)) : Ω.d V (g.left.appTop a) = (Ω.presheaf.map g.op).hom (Ω.d U a) := by
  refine Ω.toSheaf_eq_map g _ _ fun c c' hV hW ↦ ?_
  refine Eq.trans ?_ (Scheme.Hom.kaehlerChartMap_d _ _ _ (MorphismProperty.Over.w g) c c' hV hW
    (U.left.presheaf.map (homOfLE le_top).op a)).symm
  change CommRingCat.KaehlerDifferential.d _ = _
  congr 1
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
  rfl

end ComplementaryLemmas

import Canon.AlgebraicGeometry.DModule.Tempered
import Canon.Geometry.Manifold.Analytic.Subanalytic.Sanity
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

universe w

open scoped Manifold ContDiff
open TopologicalSpace CategoryTheory Limits Opposite Set

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ω M] [I.Boundaryless]

variable (M) in
/-- The constant presheaf `U ↦ ℂ` of `ℂ`-vector spaces, identities as restrictions. -/
abbrev constPresheaf : (TopCat.of M).Presheaf (ModuleCat.{0} ℂ) :=
  (Functor.const _).obj (ModuleCat.of ℂ ℂ)

variable (M) in
/-- The zero presheaf `U ↦ 0`. -/
abbrev zeroPresheaf : (TopCat.of M).Presheaf (ModuleCat.{0} ℂ) :=
  (Functor.const _).obj (ModuleCat.of ℂ PUnit)

open Classical in
variable (M) in
/-- The presheaf form of `ℂ_{U₀}`, extension by zero from an open `U₀`: sections over `V`
are the functions on the proposition `V ⊆ U₀` (so `ℂ` if `V ⊆ U₀`, `0` otherwise); restriction is
the identity where both opens lie in `U₀`, and zero otherwise. Its sheafification is `ℂ_{U₀}`. -/
def extZeroPresheaf (U₀ : Opens M) : (TopCat.of M).Presheaf (ModuleCat.{0} ℂ) where
  obj V := ModuleCat.of ℂ (PLift (V.unop ≤ U₀) → ℂ)
  map {V _} _ := ModuleCat.ofHom
    { toFun := fun s _ => if hV : V.unop ≤ U₀ then s ⟨hV⟩ else 0
      map_add' := fun s t => funext fun _ => by
        split_ifs <;> simp only [Pi.add_apply, add_zero]
      map_smul' := fun c s => funext fun _ => by
        split_ifs <;> simp only [Pi.smul_apply, RingHom.id_apply, smul_zero] }
  map_id V := ModuleCat.hom_ext <| LinearMap.ext fun s => funext fun h => by
    change (if hV : V.unop ≤ U₀ then s ⟨hV⟩ else 0) = s h
    rw [dif_pos h.down]
  map_comp {X V _} i _ := ModuleCat.hom_ext <| LinearMap.ext fun s => funext fun _ => by
    change (if hX : X.unop ≤ U₀ then s ⟨hX⟩ else 0) =
      if hV : V.unop ≤ U₀ then (if hX : X.unop ≤ U₀ then s ⟨hX⟩ else 0) else 0
    by_cases hV : V.unop ≤ U₀
    · rw [dif_pos hV]
    · rw [dif_neg hV, dif_neg fun hX => hV ((leOfHom i.unop).trans hX)]

/-- The section `1` of `ℂ_{U₀}` over `V` (zero unless `V ⊆ U₀`). -/
def extZeroOne (U₀ V : Opens M) : (extZeroPresheaf M U₀).obj (op V) :=
  (fun _ => 1 : PLift (V ≤ U₀) → ℂ)

/-- Restriction is transitive. -/
theorem restrict_restrict {A B C : Opens M} (i : A ≤ B) (j : B ≤ C)
    (u : distributionSections I M C) :
    distributionRestrict i (distributionRestrict j u) = distributionRestrict (i.trans j) u :=
  (congrArg (fun g => ModuleCat.Hom.hom g u)
    ((distributionPresheaf I M).map_comp (homOfLE j).op (homOfLE i).op)).symm

/-- Restriction along `U ≤ U` is the identity. -/
theorem restrict_self {U : Opens M} (u : distributionSections I M U) :
    distributionRestrict le_rfl u = u := by
  refine Subtype.ext <| funext fun x => DFunLike.ext _ _ fun χ => ?_
  show u.1 x (TestFunction.monoCLM ℝ χ) = u.1 x χ
  congr 1
  ext z
  simp only [TestFunction.monoCLM_apply, le_refl, and_self, ↓reduceIte]

/-- Over an empty open set the only distribution is `0`. -/
theorem sections_eq_zero_of_empty (V : Opens M) (hV : (V : Set M) = ∅)
    (u : distributionSections I M V) : u = 0 := by
  refine Subtype.ext <| funext fun x => DFunLike.ext _ _ fun χ => ?_
  have hχ : χ = 0 := TestFunction.ext fun z => image_eq_zero_of_notMem_tsupport fun h =>
    eq_empty_iff_forall_notMem.1 hV _ (χ.tsupport_subset h).2
  rw [hχ]
  simp only [map_zero, ZeroMemClass.coe_zero, Pi.zero_apply]

/-- A distribution on `V` is tempered at every point off `closure V`. -/
theorem tempered_of_notMem_closure {V : Opens M} (u : distributionSections I M V) {p : M}
    (hp : p ∉ closure (V : Set M)) : IsTemperedDistributionAt u p := by
  refine ⟨⟨(closure (V : Set M))ᶜ, isClosed_closure.isOpen_compl⟩, hp, 0, ?_⟩
  have h : ((V ⊓ ⟨(closure (V : Set M))ᶜ, isClosed_closure.isOpen_compl⟩ : Opens M) : Set M) =
      ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
    rw [Opens.coe_inf] at hz
    exact hz.2 (subset_closure hz.1)
  exact (sections_eq_zero_of_empty I _ h _).trans (sections_eq_zero_of_empty I _ h _).symm

/-- A linear map out of `ℂ` is `c ↦ c • f 1`. -/
theorem linear_apply_eq_smul_one {X : Type} [AddCommGroup X] [Module ℂ X] (f : ℂ →ₗ[ℂ] X)
    (c : ℂ) : f c = c • f 1 := by
  rw [← f.map_smul, smul_eq_mul, mul_one]

/-- The family `c ↦ c • u|_V` attached to a distribution `u` on `U`. -/
def constFamily (U : Opens M) (u : distributionSections I M U) :
    (V : {V : Opens M // V ≤ U}) →
      (constPresheaf M).obj (op V.1) →ₗ[ℂ] (distributionPresheaf I M).obj (op V.1) :=
  fun V => LinearMap.toSpanSingleton ℂ _ (distributionRestrict V.2 u)

/-- `Γ(U; TH(ℂ)) → 𝒟𝑏_M(U)`, `φ ↦ φ_U(1)`, is bijective: every distribution on `U`
gives a tempered homomorphism (`TH(ℂ_M) = 𝒟𝑏_M`). Catches ⸢relatively compact⸣ read in `M` (a
distribution on `U` need not be tempered at `∂U`) and a carrier without naturality.
Catalogue: rt-def-sheaf-tempered-homomorphisms-r-constructible-sheaf-distribut. -/
theorem temperedHom_const_bijective (U : Opens M) :
    Function.Bijective fun φ : temperedHomSections I (constPresheaf M) U =>
      φ.1 ⟨U, le_rfl⟩ (1 : ℂ) := by
  have key : ∀ (φ : temperedHomSections I (constPresheaf M) U) (V : {V : Opens M // V ≤ U})
      (c : ℂ), φ.1 V c = c • distributionRestrict V.2 (φ.1 ⟨U, le_rfl⟩ (1 : ℂ)) := fun φ V c =>
    (linear_apply_eq_smul_one (φ.1 V) c).trans (congrArg (c • ·) (φ.2.1 U V.1 le_rfl V.2 (1 : ℂ)))
  refine ⟨fun φ ψ h => Subtype.ext (funext fun V => LinearMap.ext fun c => ?_), fun y => ?_⟩
  · rw [key φ V c, key ψ V c]
    exact congrArg (fun x => c • distributionRestrict V.2 x) h
  obtain ⟨u, rfl⟩ : ∃ u : distributionSections I M U, u = y := ⟨y, rfl⟩
  refine ⟨⟨constFamily I U u, fun V W hV hW s => ?_, fun V _ h₂ _ s p => ?_⟩, ?_⟩
  · show s • distributionRestrict (hW.trans hV) u =
      distributionRestrict hW (s • distributionRestrict hV u)
    simp only [map_smul, restrict_restrict]
  · show IsTemperedDistributionAt (s • distributionRestrict V.2 u) p
    by_cases hp : p ∈ U
    · refine ⟨U, hp, s • u, ?_⟩
      simp only [map_smul, restrict_restrict]
    · exact tempered_of_notMem_closure I _ fun h => hp (h₂ h)
  · show (1 : ℂ) • distributionRestrict le_rfl u = u
    rw [one_smul, restrict_self]

/-- Degenerate case: `Γ(U; TH(0)) = 0` for the zero presheaf. Catches a carrier that is not a
space of homomorphisms out of `F` (e.g. values not linear in `s`).
Catalogue: rt-def-sheaf-tempered-homomorphisms-r-constructible-sheaf-distribut. -/
theorem temperedHomSections_zero_subsingleton (U : Opens M) :
    Subsingleton (temperedHomSections I (zeroPresheaf M) U) :=
  ⟨fun φ ψ => Subtype.ext (funext fun V => LinearMap.ext fun s => by
    rw [show s = 0 from rfl, map_zero, map_zero])⟩

/-- The `⊆` half of Cor. 3.16 for `ℂ_{U₀}` (presheaf form): a section `φ` of `TH(ℂ_{U₀})` over
`Q` gives the distribution `φ_{U₀ ∩ Q}(1)` on `U₀ ∩ Q`, and it is tempered at every point of `Q`.
The hypothesis `hB` (every point of `Q` has an open neighbourhood `B`, relatively compact in `Q`,
with `U₀ ∩ B` subanalytic) holds for `U₀` subanalytic by Kashiwara §2 and is not in Canon. The
proof uses the temperedness clause on `V = U₀ ∩ B`. Catches temperedness dropped or imposed only
at points of `V` (then `TH(ℂ_{U₀})` is `Hom(ℂ_{U₀}, 𝒟𝑏_M)`, and a distribution on `U₀ ∩ Q` need not
be tempered at `Q ∩ ∂U₀`).
Catalogue: rt-def-sheaf-tempered-homomorphisms-r-constructible-sheaf-distribut. -/
theorem temperedHom_extZero_tempered (U₀ Q : Opens M)
    (φ : temperedHomSections I (extZeroPresheaf M U₀) Q)
    (hB : ∀ p ∈ Q, ∃ B : Opens M, p ∈ B ∧ IsCompact (closure (B : Set M)) ∧
      closure (B : Set M) ⊆ Q ∧ IsSubanalytic I ((U₀ ⊓ B : Opens M) : Set M)) :
    ∀ p ∈ Q, IsTemperedDistributionAt (φ.1 ⟨U₀ ⊓ Q, inf_le_right⟩ (extZeroOne U₀ _)) p := by
  intro p hp
  obtain ⟨B, hpB, hBc, hBQ, hBs⟩ := hB p hp
  have hVle : U₀ ⊓ B ≤ U₀ ⊓ Q := inf_le_inf_left U₀ fun x hx => hBQ (subset_closure hx)
  have hcl : closure ((U₀ ⊓ B : Opens M) : Set M) ⊆ closure (B : Set M) :=
    closure_mono (by rw [Opens.coe_inf]; exact inter_subset_right)
  obtain ⟨W, hpW, v, e⟩ := φ.2.2 ⟨U₀ ⊓ B, hVle.trans inf_le_right⟩
    (hBc.of_isClosed_subset isClosed_closure hcl) (hcl.trans hBQ) hBs (extZeroOne U₀ _) p
  have h1 : ((extZeroPresheaf M U₀).map (homOfLE hVle).op).hom (extZeroOne U₀ (U₀ ⊓ Q)) =
      extZeroOne U₀ (U₀ ⊓ B) :=
    funext fun _ => dif_pos inf_le_left
  have hnat : φ.1 ⟨U₀ ⊓ B, hVle.trans inf_le_right⟩ (extZeroOne U₀ _) =
      distributionRestrict hVle (φ.1 ⟨U₀ ⊓ Q, inf_le_right⟩ (extZeroOne U₀ _)) :=
    (congrArg (φ.1 ⟨U₀ ⊓ B, hVle.trans inf_le_right⟩) h1.symm).trans
      (φ.2.1 (U₀ ⊓ Q) (U₀ ⊓ B) inf_le_right hVle (extZeroOne U₀ _))
  obtain ⟨u, hu⟩ : ∃ u : distributionSections I M (U₀ ⊓ Q),
      φ.1 ⟨U₀ ⊓ Q, inf_le_right⟩ (extZeroOne U₀ _) = u := ⟨_, rfl⟩
  rw [hu] at hnat ⊢
  refine ⟨B ⊓ W, ⟨hpB, hpW⟩, distributionRestrict inf_le_right v, ?_⟩
  have hX : U₀ ⊓ Q ⊓ (B ⊓ W) ≤ U₀ ⊓ B ⊓ W := fun x hx => ⟨⟨hx.1.1, hx.2.1⟩, hx.2.2⟩
  have k := congrArg (distributionRestrict hX) e
  rw [hnat, restrict_restrict, restrict_restrict, restrict_restrict] at k
  rw [restrict_restrict]
  exact k

/-- A natural family whose values extend to global distributions is tempered (the easy half of
the agreement of the §0.6 form with Definition 3.13). Catches the §0.6 form without its
extension condition, and Definition 3.13 asking temperedness on `V` not relatively compact in `U`.
Catalogue: rt-con-functor-th-tempered-sections-distributions-hyperfunctions-al. -/
theorem extendableHomSections_le (F : (TopCat.of M).Presheaf (ModuleCat.{0} ℂ)) (U : Opens M) :
    extendableHomSections I F U ≤ temperedHomSections I F U := by
  intro φ hφ
  refine ⟨hφ.1, fun V h₁ h₂ h₃ s p => ?_⟩
  obtain ⟨u, hu⟩ := hφ.2 V h₁ h₂ h₃ s
  refine ⟨⊤, trivial, u, ?_⟩
  rw [← hu]
  exact restrict_restrict I _ _ u

/-- The restrictions `c ↦ c • u|_V` of a global distribution `u` form a section of the §0.6 form
of `TH(ℂ)` over every `U`. Catches an extension condition that no family satisfies.
Catalogue: rt-con-functor-th-tempered-sections-distributions-hyperfunctions-al. -/
theorem constFamily_mem_extendable (U : Opens M) (u : distributionSections I M ⊤) :
    constFamily I U (distributionRestrict le_top u) ∈
      extendableHomSections I (constPresheaf M) U := by
  refine ⟨fun V W hV hW s => ?_, fun V _ _ _ s => ⟨s • u, ?_⟩⟩
  · show s • distributionRestrict (hW.trans hV) (distributionRestrict le_top u) =
      distributionRestrict hW (s • distributionRestrict hV (distributionRestrict le_top u))
    simp only [map_smul, restrict_restrict]
  · show distributionRestrict le_top (s • u) =
      s • distributionRestrict V.2 (distributionRestrict le_top u)
    simp only [map_smul, restrict_restrict]

/-- Degenerate case: over the empty open every family qualifies, since `𝒟𝑏_M(∅) = 0`. Catches
an extension or naturality condition imposed on opens not contained in `U`.
Catalogue: rt-con-functor-th-tempered-sections-distributions-hyperfunctions-al. -/
theorem extendableHomSections_bot (F : (TopCat.of M).Presheaf (ModuleCat.{0} ℂ)) :
    extendableHomSections I F ⊥ = ⊤ := by
  have h0 : ∀ V : Opens M, V ≤ ⊥ → ∀ u : distributionSections I M V, u = 0 := fun V hV =>
    sections_eq_zero_of_empty I V (by rw [le_bot_iff.1 hV, Opens.coe_bot])
  refine eq_top_iff.2 fun φ _ => ⟨fun V W hV hW s => ?_, fun V _ _ _ s => ⟨0, ?_⟩⟩
  · exact (h0 W (hW.trans hV) _).trans (h0 W (hW.trans hV) _).symm
  · exact (h0 V.1 V.2 _).trans (h0 V.1 V.2 _).symm

/-- Degenerate case: the zero sheaf is an object of `ℝ-Const(M)`, and `TH` of it is zero.
Catches a source category excluding the zero sheaf, and `TH(F)` not built from `F`.
Catalogue: rt-con-th-contravariant-functor-r-constructible-sheaves-d-m-modules. -/
theorem temperedHomFunctor_obj_isZero [T2Space M] (F : (TopCat.of M).Sheaf (ModuleCat.{0} ℂ))
    (hF : IsZero F) :
    ∃ hF' : F.IsRConstructible I, IsZero ((temperedHomFunctor I).obj (op ⟨F, hF'⟩)) := by
  refine ⟨isRConstructible_of_isZero I F hF, Functor.isZero _ fun U => ?_⟩
  have hV : ∀ V : Opens M, Subsingleton (F.obj.obj (op V)) := fun V =>
    ModuleCat.subsingleton_of_isZero (((sheafToPresheaf _ _).map_isZero hF).obj (op V))
  have : Subsingleton (temperedHomSections I F.obj U.unop) :=
    ⟨fun φ ψ => Subtype.ext (funext fun V => LinearMap.ext fun s => by
      rw [Subsingleton.elim s 0, map_zero, map_zero])⟩
  exact @ModuleCat.isZero_of_subsingleton ℂ _ _ this

/-- Multiplication by `c` as an endomorphism of an object of `ℝ-Const(M)`. -/
def smulEndo (c : ℂ) (F : RConstructibleSheaf I M) : F ⟶ F :=
  ObjectProperty.homMk ⟨{
    app := fun _ => ModuleCat.ofHom (c • LinearMap.id)
    naturality := fun _ _ f => ModuleCat.hom_ext <| LinearMap.ext fun s =>
      ((F.obj.obj.map f).hom.map_smul c s).symm }⟩

/-- `TH(c • 𝟙_F)` is multiplication by `c` on sections: `TH(*)` is contravariant by
precomposition and `ℂ`-linear. Catches a functor not acting by precomposition (e.g. the identity
on every morphism, or postcomposition with a fixed map).
Catalogue: rt-con-th-contravariant-functor-r-constructible-sheaves-d-m-modules. -/
theorem temperedHomFunctor_map_smulEndo (c : ℂ) (F : RConstructibleSheaf I M)
    (U : (Opens (TopCat.of M))ᵒᵖ) (φ : temperedHomSections I F.obj.obj U.unop) :
    ((((temperedHomFunctor I).map (smulEndo I c F).op).app U).hom φ :
      temperedHomSections I F.obj.obj U.unop) = c • φ :=
  Subtype.ext (funext fun V => LinearMap.ext fun s => (φ.1 V).map_smul c s)

omit [FiniteDimensional ℝ E] [IsManifold I ω M] [I.Boundaryless] in
/-- Non-instance: a skyscraper sheaf with infinite-dimensional value is not an object of
`ℝ-Const(M)` (its stalk at the point is the value). Catches `TH(*)` defined on weakly
R-constructible sheaves (a skyscraper at a subanalytic point is one).
Catalogue: rt-con-th-contravariant-functor-r-constructible-sheaves-d-m-modules. -/
theorem rConstructibleSheaf_ne_skyscraper (p₀ : M)
    [∀ U : Opens (TopCat.of M), Decidable (p₀ ∈ U)] (A : ModuleCat.{0} ℂ)
    (hA : ¬ FiniteDimensional ℂ A) (G : RConstructibleSheaf I M) :
    G.obj ≠ skyscraperSheaf (X := TopCat.of M) p₀ A := fun h =>
  not_isRConstructible_skyscraper I p₀ A hA (h ▸ G.property)

/-- Degree `n` of `TH(G')` is `TH(G'^{-n})` (contravariance reverses degrees, with no shift).
Catches a shifted reindexing.
Catalogue: rt-con-derived-tempered-distribution-functor-rth. -/
theorem temperedHomComplex_X (K : CochainComplex (RConstructibleSheaf I M) ℤ) (n : ℤ) :
    ((temperedHomComplex I).obj (op K)).X n = (temperedHomFunctor I).obj (op (K.X (-n))) :=
  rfl

/-- Degenerate case: `RTH` of a zero complex is zero. Catches `RTH` not built degreewise from
`TH` (e.g. a constant functor).
Catalogue: rt-con-derived-tempered-distribution-functor-rth. -/
theorem derivedTemperedHom_obj_isZero
    [HasDerivedCategory.{w} ((TopCat.of M).Presheaf (ModuleCat.{0} ℂ))]
    (K : CochainComplex (RConstructibleSheaf I M) ℤ) (hK : IsZero K) :
    IsZero ((derivedTemperedHom I).obj (op K)) := by
  refine DerivedCategory.Q.map_isZero ?_
  rw [IsZero.iff_id_eq_zero]
  ext n : 1
  exact ((temperedHomFunctor I).map_isZero
    ((HomologicalComplex.eval _ _ (-n)).map_isZero hK).op).eq_of_src _ _

/-- A complex `G'` concentrated in degree `0` goes to a complex concentrated in degree `0`, with
value `TH(G'^0)` there (the single-complex case of `RTH(F) = TH(F)`). Catches a degree shift.
Catalogue: rt-con-derived-tempered-distribution-functor-rth. -/
theorem temperedHomComplex_concentrated (K : CochainComplex (RConstructibleSheaf I M) ℤ)
    (hK : ∀ n ≠ 0, IsZero (K.X n)) :
    (∀ n ≠ 0, IsZero (((temperedHomComplex I).obj (op K)).X n)) ∧
      ((temperedHomComplex I).obj (op K)).X 0 = (temperedHomFunctor I).obj (op (K.X 0)) :=
  ⟨fun n hn => (temperedHomFunctor I).map_isZero (hK (-n) (neg_ne_zero.2 hn)).op, rfl⟩

/-- For `G'` concentrated in degree `0`, `H⁰(RTH(G')) ≅ TH(G'^0)`: the single-complex case of
`RTH(F) = TH(F)`, read in the derived category. Catches `RTH` not built from `TH` through `Q`
(the zero functor, or `Q` replaced by a functor to zero, fails it whenever `TH(G'^0) ≠ 0`) and a
degree shift.
Catalogue: rt-con-derived-tempered-distribution-functor-rth. -/
theorem derivedTemperedHom_homology_zero
    [HasDerivedCategory.{w} ((TopCat.of M).Presheaf (ModuleCat.{0} ℂ))]
    (K : CochainComplex (RConstructibleSheaf I M) ℤ) (hK : ∀ n ≠ 0, IsZero (K.X n)) :
    Nonempty ((DerivedCategory.homologyFunctor _ 0).obj ((derivedTemperedHom I).obj (op K)) ≅
      (temperedHomFunctor I).obj (op (K.X 0))) := by
  obtain ⟨hz, h0⟩ := temperedHomComplex_concentrated I K hK
  set T := (temperedHomComplex I).obj (op K)
  exact ⟨(DerivedCategory.homologyFunctorFactors _ 0).app T ≪≫
    (T.isoHomologyπ (-1) 0 (by simp) ((hz (-1) (by decide)).eq_of_src _ _)).symm ≪≫
    T.iCyclesIso 0 1 (by simp) ((hz 1 one_ne_zero).eq_of_tgt _ _) ≪≫ eqToIso h0⟩

end

import Canon.AlgebraicTopology.FactorizationHomology.NonabelianPoincare.Sections

universe u

open CategoryTheory Limits TopologicalSpace Topology Opposite Set

noncomputable section

namespace NonabelianPoincareSectionsSanity

open SectionedSerreFibration

/-- The identity of a space is a Serre fibration.
Catalogue: ht-def-support-of-a-simplex-of-sections-of-a-fibration. -/
theorem isSerreFibration_id (B : TopCat.{u}) : TopCat.IsSerreFibration (𝟙 B) :=
  fun _ _ H hH => ⟨H, hH, by ext; rfl⟩

/-- The inclusion of the point `0` into `[0, 1]` is not a Serre fibration: the path `r ↦ r`
does not lift.
Catalogue: ht-def-support-of-a-simplex-of-sections-of-a-fibration. -/
theorem not_isSerreFibration_const :
    ¬ TopCat.IsSerreFibration (TopCat.ofHom (ContinuousMap.const PUnit.{1} (0 : unitInterval)) :
      TopCat.of PUnit ⟶ TopCat.of unitInterval) := fun h => by
  obtain ⟨G, -, hG⟩ := h 0 (ContinuousMap.const _ PUnit.unit) ⟨fun p => p.2, continuous_snd⟩
    fun _ => rfl
  have h01 : (0 : unitInterval) = 1 := congrArg (fun F => F (fun i => i.elim0, 1)) hG
  exact zero_ne_one (congrArg Subtype.val h01)

/-- The degenerate example (fibre a point): `𝟙 M` with section `𝟙 M`.
Catalogue: ht-def-support-of-a-simplex-of-sections-of-a-fibration. -/
def trivialFibration (B : TopCat.{u}) : SectionedSerreFibration B :=
  ⟨RetractiveSpace.mk' (𝟙 B) (𝟙 B) (Category.id_comp _), isSerreFibration_id B⟩

variable {M : TopCat.{u}} (E : SectionedSerreFibration M) {n : SimplexCategory}

/-- `s` is a section of `p`.
Catalogue: ht-def-support-of-a-simplex-of-sections-of-a-fibration. -/
theorem sect_comp_proj : E.sect ≫ E.proj = 𝟙 M := E.toRetractiveSpace.sect_proj

/-- `p (s x) = x`. -/
theorem proj_sect (x : M) : E.proj.hom (E.sect.hom x) = x :=
  congrArg (fun φ : M ⟶ M => φ.hom x) (sect_comp_proj E)

/-- The constant simplex at the section, `(t, x) ↦ s x`.
Catalogue: ht-def-support-of-a-simplex-of-sections-of-a-fibration. -/
def constSimplex (n : SimplexCategory) : E.Simplex n :=
  ⟨E.sect.hom.comp ContinuousMap.snd, fun q => proj_sect E q.2⟩

/-- Every simplex is trivial on `∅`.
Catalogue: ht-def-support-of-a-simplex-of-sections-of-a-fibration. -/
theorem isTrivialOn_empty (f : E.Simplex n) : f.IsTrivialOn ∅ := fun _ _ h => h.elim

/-- Triviality passes to smaller open sets.
Catalogue: ht-def-support-of-a-simplex-of-sections-of-a-fibration. -/
theorem isTrivialOn_mono {f : E.Simplex n} {U V : Set M} (h : f.IsTrivialOn V) (hUV : U ⊆ V) :
    f.IsTrivialOn U := fun t x hx => h t x (hUV hx)

/-- The section is trivial on all of `M`.
Catalogue: ht-def-support-of-a-simplex-of-sections-of-a-fibration. -/
theorem constSimplex_isTrivialOn_univ : (constSimplex E n).IsTrivialOn univ := fun _ _ _ => rfl

/-- The support is closed.
Catalogue: ht-def-support-of-a-simplex-of-sections-of-a-fibration. -/
theorem isClosed_support (f : E.Simplex n) : IsClosed f.support := isClosed_closure

/-- `f` is trivial off its support.
Catalogue: ht-def-support-of-a-simplex-of-sections-of-a-fibration. -/
theorem isTrivialOn_compl_support (f : E.Simplex n) : f.IsTrivialOn f.supportᶜ :=
  fun t _ hx => not_not.1 fun hne => hx (subset_closure ⟨t, hne⟩)

/-- The support is the least closed `K` with `f` trivial on `M ∖ K`.
Catalogue: ht-def-support-of-a-simplex-of-sections-of-a-fibration. -/
theorem support_subset (f : E.Simplex n) {K : Set M} (hK : IsClosed K) (hf : f.IsTrivialOn Kᶜ) :
    f.support ⊆ K :=
  closure_minimal (fun x ⟨t, ht⟩ => not_not.1 fun hx => ht (hf t x hx)) hK

/-- The section has empty support.
Catalogue: ht-def-support-of-a-simplex-of-sections-of-a-fibration. -/
theorem support_constSimplex : (constSimplex E n).support = ∅ :=
  subset_empty_iff.1 (support_subset E _ isClosed_empty fun _ _ _ => rfl)

/-- For the identity fibration every simplex equals the section, so its support is empty.
Catalogue: ht-def-support-of-a-simplex-of-sections-of-a-fibration. -/
theorem support_trivialFibration (f : (trivialFibration M).Simplex n) : f.support = ∅ :=
  subset_empty_iff.1 (support_subset _ f isClosed_empty fun t x _ => f.2 (t, x))

/-- A simplex with a point `x` where `f(t, x) ≠ s(x)` has `x` in its support.
Catalogue: ht-def-support-of-a-simplex-of-sections-of-a-fibration. -/
theorem mem_support_of_ne (f : E.Simplex n) {t x} (h : f.1 (t, x) ≠ E.sect.hom x) :
    x ∈ f.support := subset_closure ⟨t, h⟩

/-- The section over `U` as an `n`-simplex of `Γ(U; E)`.
Catalogue: ht-def-simplicial-sets-of-sections-and-of-compactly-supported-secti. -/
def sectSimplex (U : Opens M) (n : SimplexCategoryᵒᵖ) : (E.sections U).obj n :=
  ⟨E.sect.hom.comp (⟨fun q => q.2.1, continuous_subtype_val.comp continuous_snd⟩),
    fun q => proj_sect E q.2.1⟩

/-- `Γ(U; E)` has an `n`-simplex in every degree.
Catalogue: ht-def-simplicial-sets-of-sections-and-of-compactly-supported-secti. -/
theorem sections_nonempty (U : Opens M) (n : SimplexCategoryᵒᵖ) :
    Nonempty ((E.sections U).obj n) := ⟨sectSimplex E U n⟩

/-- For the identity fibration, `Γ(U; E)` has exactly one simplex in each degree.
Catalogue: ht-def-simplicial-sets-of-sections-and-of-compactly-supported-secti. -/
theorem subsingleton_sections_trivialFibration (U : Opens M) (n : SimplexCategoryᵒᵖ) :
    Subsingleton (((trivialFibration M).sections U).obj n) :=
  ⟨fun f g => Subtype.ext (ContinuousMap.ext fun q => (f.2 q).trans (g.2 q).symm)⟩

/-- The section over `U` has compact (empty) support: an `n`-simplex of `Γc(U; E)`.
Catalogue: ht-def-simplicial-sets-of-sections-and-of-compactly-supported-secti. -/
def sectCompactSimplex (U : Opens M) (n : SimplexCategoryᵒᵖ) : (E.compactSections U).obj n :=
  ⟨(sectSimplex E U n).1, (sectSimplex E U n).2, by
    have h : E.toRetractiveSpace.support U (sectSimplex E U n).1 = ∅ := by
      rw [RetractiveSpace.support, closure_empty_iff]
      exact eq_empty_of_forall_notMem fun _ ⟨_, ht⟩ => ht rfl
    rw [h]; exact isCompact_empty⟩

/-- The inclusion `Γc(U; E) ⊆ Γ(U; E)` is injective in each degree.
Catalogue: ht-def-simplicial-sets-of-sections-and-of-compactly-supported-secti. -/
theorem compactSectionsIncl_injective (U : Opens M) (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((E.compactSectionsIncl U).app n) :=
  fun _ _ h => Subtype.ext (congrArg (fun g : (E.sections U).obj n => g.1) h)

/-- A simplex of `Γ(U; E)` lies in `Γc(U; E)` iff its support in `U` is compact.
Catalogue: ht-def-simplicial-sets-of-sections-and-of-compactly-supported-secti. -/
theorem mem_range_compactSectionsIncl_iff (U : Opens M) (n : SimplexCategoryᵒᵖ)
    (f : (E.sections U).obj n) :
    f ∈ range ((E.compactSectionsIncl U).app n) ↔
      IsCompact (E.toRetractiveSpace.support U f.1) :=
  ⟨fun ⟨g, hg⟩ => hg ▸ g.2.2, fun h => ⟨⟨f.1, f.2, h⟩, rfl⟩⟩

/-- The section with the constant nullhomotopy, an `n`-simplex of `Γ_K(M; E)`.
Catalogue: ht-not-k-m-e-sections-with-a-nullhomotopy-outside-a-compact-set. -/
def constNullSimplex (K : Compacts M) (n : SimplexCategoryᵒᵖ) :
    (E.nullhomotopicSections K).obj n :=
  ⟨(E.sect.hom.comp ContinuousMap.snd,
      E.sect.hom.comp ⟨fun q => q.1.2.1, continuous_subtype_val.comp
        (continuous_snd.comp continuous_fst)⟩),
    fun q => proj_sect E q.2, fun q => proj_sect E q.1.2.1, fun _ _ => rfl, fun _ _ => rfl⟩

/-- For the identity fibration, `Γ_K(M; E)` has exactly one simplex in each degree.
Catalogue: ht-not-k-m-e-sections-with-a-nullhomotopy-outside-a-compact-set. -/
theorem subsingleton_nullhomotopicSections_trivialFibration (K : Compacts M)
    (n : SimplexCategoryᵒᵖ) :
    Subsingleton (((trivialFibration M).nullhomotopicSections K).obj n) :=
  ⟨fun σ τ => Subtype.ext (Prod.ext
    (ContinuousMap.ext fun q => (σ.2.1 q).trans (τ.2.1 q).symm)
    (ContinuousMap.ext fun q => (σ.2.2.1 q).trans (τ.2.2.1 q).symm))⟩

/-- A simplex of `Γ_K(M; E)` is the section at time `1` of its nullhomotopy.
Catalogue: ht-not-k-m-e-sections-with-a-nullhomotopy-outside-a-compact-set. -/
theorem nullhomotopicSections_one {K : Compacts M} {n : SimplexCategoryᵒᵖ}
    (σ : (E.nullhomotopicSections K).obj n) (t) (x : ((K : Set M)ᶜ : Set M)) :
    σ.1.2 ((t, x), 1) = E.sect.hom x.1 := σ.2.2.2.2 t x

/-- Enlarging `K` keeps the family of sections and restricts the nullhomotopy.
Catalogue: ht-not-k-m-e-sections-with-a-nullhomotopy-outside-a-compact-set. -/
theorem nullhomotopicSectionsFunctor_map_fst {K L : Compacts M} (i : K ⟶ L)
    {n : SimplexCategoryᵒᵖ} (σ : (E.nullhomotopicSections K).obj n) :
    ((E.nullhomotopicSectionsFunctor.map i).app n σ).1.1 = σ.1.1 := rfl

/-- The restricted nullhomotopy agrees with the original one on `M ∖ L`.
Catalogue: ht-not-k-m-e-sections-with-a-nullhomotopy-outside-a-compact-set. -/
theorem nullhomotopicSectionsFunctor_map_snd {K L : Compacts M} (i : K ⟶ L)
    {n : SimplexCategoryᵒᵖ} (σ : (E.nullhomotopicSections K).obj n) (t)
    (x : ((L : Set M)ᶜ : Set M)) (r : unitInterval) :
    ((E.nullhomotopicSectionsFunctor.map i).app n σ).1.2 ((t, x), r) =
      σ.1.2 ((t, ⟨x.1, fun h => x.2 (leOfHom i h)⟩), r) := rfl

/-- `∅` is a compact subset of every `U`.
Catalogue: ht-not-k-m-e-sections-with-a-nullhomotopy-outside-a-compact-set. -/
theorem bot_mem_compactsIn (U : Opens M) : compactsIn U (⊥ : Compacts M) := by
  simp only [compactsIn, Compacts.coe_bot, empty_subset]

/-- The compact subsets of `U` are closed under unions (the poset is filtered).
Catalogue: ht-not-k-m-e-sections-with-a-nullhomotopy-outside-a-compact-set. -/
theorem sup_mem_compactsIn {U : Opens M} {K L : Compacts M} (hK : compactsIn U K)
    (hL : compactsIn U L) : compactsIn U (K ⊔ L) := by
  simp only [compactsIn, Compacts.coe_sup]
  exact union_subset hK hL

/-- The only compact subset of `∅` is `∅`.
Catalogue: ht-not-k-m-e-sections-with-a-nullhomotopy-outside-a-compact-set. -/
theorem eq_bot_of_mem_compactsIn_bot {K : Compacts M} (hK : compactsIn ⊥ K) : K = ⊥ :=
  Compacts.ext (subset_empty_iff.1 (by simpa only [compactsIn, Opens.coe_bot] using hK))

section Hausdorff

variable [T2Space M]

/-- The extension by `s` of a simplex of `Γc(U; E)` is the simplex over `U`.
Catalogue: ht-not-k-m-e-sections-with-a-nullhomotopy-outside-a-compact-set. -/
theorem extendBySection_of_mem {U : Opens M} {n : SimplexCategoryᵒᵖ}
    (f : (E.compactSections U).obj n) (t) {x : M} (hx : x ∈ U) :
    E.extendBySection f (t, x) = f.1 (t, ⟨x, hx⟩) := dif_pos hx

/-- The extension by `s` of a simplex of `Γc(U; E)` is `s` off `U`.
Catalogue: ht-not-k-m-e-sections-with-a-nullhomotopy-outside-a-compact-set. -/
theorem extendBySection_of_notMem {U : Opens M} {n : SimplexCategoryᵒᵖ}
    (f : (E.compactSections U).obj n) (t) {x : M} (hx : x ∉ U) :
    E.extendBySection f (t, x) = E.sect.hom x := dif_neg hx

omit [T2Space M] in
/-- The support in `M` of a simplex of `Γc(U; E)` lies in `U`.
Catalogue: ht-not-k-m-e-sections-with-a-nullhomotopy-outside-a-compact-set. -/
theorem compactSupport_subset {U : Opens M} {n : SimplexCategoryᵒᵖ}
    (f : (E.compactSections U).obj n) : (E.compactSupport f : Set M) ⊆ U := by
  rintro _ ⟨y, -, rfl⟩; exact y.2

omit [T2Space M] in
/-- The section over `U` has empty support in `M`.
Catalogue: ht-not-k-m-e-sections-with-a-nullhomotopy-outside-a-compact-set. -/
theorem compactSupport_sectCompactSimplex (U : Opens M) (n : SimplexCategoryᵒᵖ) :
    E.compactSupport (sectCompactSimplex E U n) = ⊥ := by
  refine Compacts.ext (eq_empty_of_forall_notMem ?_)
  rintro _ ⟨y, hy, rfl⟩
  have h : {u : U | ∃ t, (sectCompactSimplex E U n).1 (t, u) ≠ E.sect.hom u} = ∅ :=
    eq_empty_of_forall_notMem fun _ ⟨_, ht⟩ => ht rfl
  rw [RetractiveSpace.support, h, closure_empty] at hy
  exact hy

/-- The nullhomotopy attached to a simplex of `Γc(U; E)` is constant in time.
Catalogue: ht-not-k-m-e-sections-with-a-nullhomotopy-outside-a-compact-set. -/
theorem toNullhomotopicSections_snd {U : Opens M} {n : SimplexCategoryᵒᵖ}
    (f : (E.compactSections U).obj n) (t) (x) (r : unitInterval) :
    (E.toNullhomotopicSections f).1.2 ((t, x), r) = E.extendBySection f (t, x.1) := rfl

/-- The canonical map sends a simplex to the component of the colimit at its support.
Catalogue: ht-not-k-m-e-sections-with-a-nullhomotopy-outside-a-compact-set. -/
theorem compactSectionsToColim_app {U : Opens M} {n : SimplexCategoryᵒᵖ}
    (f : (E.compactSections U).obj n) :
    (E.compactSectionsToColim U).app n f =
      (colimit.ι ((compactsIn U).ι ⋙ E.nullhomotopicSectionsFunctor)
        ⟨E.compactSupport f, compactSupport_subset E f⟩).app n
        (E.toNullhomotopicSections f) := rfl

end Hausdorff

/-- `X` is a relative CW complex relative to `D = X`, with no cells. -/
abbrev relCWComplexUniv {X : Type u} [TopologicalSpace X] (D : Set X) (hD : D = univ) :
    RelCWComplex (univ : Set X) D where
  cell _ := PEmpty
  map _ i := i.elim
  source_eq _ i := i.elim
  continuousOn _ i := i.elim
  continuousOn_symm _ i := i.elim
  pairwiseDisjoint' x := x.2.elim
  disjointBase' _ i := i.elim
  mapsTo _ i := i.elim
  closed' A _ h := by simpa [hD] using h.2
  isClosedBase := hD ▸ isClosed_univ
  union' := by simp [hD]

/-- The degenerate example: the identity of `U`, with section the identity, is an object of
`A_U` for `k = 0`.
Catalogue: ht-con-simplicial-category-a-u-of-sectioned-serre-fibrations-with-k. -/
def trivialObj (U : Opens M) : ConnectiveSectionedFibration U 0 where
  toSectionedSerreFibration := trivialFibration (TopCat.of U)
  relCWComplex := relCWComplexUniv _ (range_eq_univ.2 fun x => ⟨x, rfl⟩)
  isConnective _ _ h := (Nat.not_lt_zero _ h).elim

/-- A `(k + 1)`-connective object of `A_U` has `k`-connective fibres.
Catalogue: ht-con-simplicial-category-a-u-of-sectioned-serre-fibrations-with-k. -/
theorem isConnective_of_succ {U : Opens M} {k : ℕ} (E : ConnectiveSectionedFibration U (k + 1)) :
    E.toRetractiveSpace.IsConnective k :=
  fun b j hj => E.isConnective b j (hj.trans k.lt_succ_self)

/-- The identity of `E`, as an `n`-simplex of `Map_{A_U}(E, E)` (constant in `|Δⁿ|`).
Catalogue: ht-con-simplicial-category-a-u-of-sectioned-serre-fibrations-with-k. -/
def idSimplex {U : Opens M} {k : ℕ} (E : ConnectiveSectionedFibration U k)
    (n : SimplexCategoryᵒᵖ) : (E.mappingSpace E).obj n :=
  ⟨ContinuousMap.fst, fun _ => rfl, fun _ _ => rfl⟩

/-- Maps into the identity fibration are unique: `Map_{A_U}(E, U)` has one simplex per degree.
Catalogue: ht-con-simplicial-category-a-u-of-sectioned-serre-fibrations-with-k. -/
theorem subsingleton_mappingSpace_trivialObj {U : Opens M}
    (E : ConnectiveSectionedFibration U 0) (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((E.mappingSpace (trivialObj U)).obj n) :=
  ⟨fun f g => Subtype.ext (ContinuousMap.ext fun q => (f.2.1 q).trans (g.2.1 q).symm)⟩

/-- A simplex of `Map_{A_U}(E, E')` is over `U`: `p' ∘ f = p ∘ pr₁`.
Catalogue: ht-con-simplicial-category-a-u-of-sectioned-serre-fibrations-with-k. -/
theorem mappingSpace_proj {U : Opens M} {k : ℕ} {E E' : ConnectiveSectionedFibration U k}
    {n : SimplexCategoryᵒᵖ} (f : (E.mappingSpace E').obj n) (q) :
    E'.proj.hom (f.1 q) = E.proj.hom q.1 := f.2.1 q

/-- A simplex of `Map_{A_U}(E, E')` respects the sections: `f(s x, t) = s'(x)`.
Catalogue: ht-con-simplicial-category-a-u-of-sectioned-serre-fibrations-with-k. -/
theorem mappingSpace_sect {U : Opens M} {k : ℕ} {E E' : ConnectiveSectionedFibration U k}
    {n : SimplexCategoryᵒᵖ} (f : (E.mappingSpace E').obj n) :
    ∀ x t, f.1 (E.sect.hom x, t) = E'.sect.hom x := f.2.2

/-- The identity of `A_U` in degree `n` is `idSimplex`, the projection `E × |Δⁿ| → E`.
Catalogue: ht-con-simplicial-category-a-u-of-sectioned-serre-fibrations-with-k. -/
theorem eId_app {U : Opens M} {k : ℕ} (E : ConnectiveSectionedFibration U k)
    (n : SimplexCategoryᵒᵖ) (x) : (eId SSet.{u} E).app n x = idSimplex E n := rfl

/-- Composition in `A_U` is `(f, g) ↦ ((e, t) ↦ g(f(e, t), t))`.
Catalogue: ht-con-simplicial-category-a-u-of-sectioned-serre-fibrations-with-k. -/
theorem eComp_app_apply {U : Opens M} {k : ℕ} {E E' E'' : ConnectiveSectionedFibration U k}
    {n : SimplexCategoryᵒᵖ} (f : (E.mappingSpace E').obj n) (g : (E'.mappingSpace E'').obj n)
    (q) : ((eComp SSet.{u} E E' E'').app n (f, g)).1 q = g.1 (f.1 q, q.2) := rfl

/-- The identity is a left unit for composition in `A_U`, simplexwise.
Catalogue: ht-con-simplicial-category-a-u-of-sectioned-serre-fibrations-with-k. -/
theorem eComp_idSimplex_left {U : Opens M} {k : ℕ} {E E' : ConnectiveSectionedFibration U k}
    {n : SimplexCategoryᵒᵖ} (f : (E.mappingSpace E').obj n) :
    (eComp SSet.{u} E E E').app n (idSimplex E n, f) = f :=
  Subtype.ext (ContinuousMap.ext fun _ => rfl)

/-- The identity is a right unit for composition in `A_U`, simplexwise.
Catalogue: ht-con-simplicial-category-a-u-of-sectioned-serre-fibrations-with-k. -/
theorem eComp_idSimplex_right {U : Opens M} {k : ℕ} {E E' : ConnectiveSectionedFibration U k}
    {n : SimplexCategoryᵒᵖ} (f : (E.mappingSpace E').obj n) :
    (eComp SSet.{u} E E' E').app n (f, idSimplex E' n) = f :=
  Subtype.ext (ContinuousMap.ext fun _ => rfl)

/-- A composite in `A_U` respects the sections: `(g ∘ f)(s x, t) = s''(x)`.
Catalogue: ht-con-simplicial-category-a-u-of-sectioned-serre-fibrations-with-k. -/
theorem eComp_sect {U : Opens M} {k : ℕ} {E E' E'' : ConnectiveSectionedFibration U k}
    {n : SimplexCategoryᵒᵖ} (f : (E.mappingSpace E').obj n) (g : (E'.mappingSpace E'').obj n)
    (x t) : ((eComp SSet.{u} E E' E'').app n (f, g)).1 (E.sect.hom x, t) = E''.sect.hom x := by
  rw [eComp_app_apply, mappingSpace_sect f x t]
  exact mappingSpace_sect g x t

end NonabelianPoincareSectionsSanity

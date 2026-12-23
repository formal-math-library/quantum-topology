import Canon.AlgebraicTopology.FactorizationHomology.Retractive
import Canon.AlgebraicTopology.ModelCategory.Transferred
import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.Sets.Compacts

universe u

open CategoryTheory Limits TopologicalSpace Topology Opposite MonoidalCategory

noncomputable section

/-- A Serre fibration `p : E → M` with a distinguished section `s : M → E`, `p ∘ s = id`: a
retractive space over `M` whose retraction is a Serre fibration.
`M` is any topological space; no manifold or Hausdorff hypothesis is imposed.
See more: Lurie, Higher Algebra, Definition 5.5.6.2.
Catalogue: ht-def-support-of-a-simplex-of-sections-of-a-fibration. -/
structure SectionedSerreFibration (M : TopCat.{u}) where
  /-- The space `E` with `p : E → M` and the section `s`. -/
  toRetractiveSpace : RetractiveSpace M
  /-- `p` is a Serre fibration. -/
  isSerreFibration : TopCat.IsSerreFibration toRetractiveSpace.proj

namespace SectionedSerreFibration

variable {M : TopCat.{u}} (E : SectionedSerreFibration M)

/-- The total space `E`.
See more: Lurie, Higher Algebra, Definition 5.5.6.2.
Catalogue: ht-def-support-of-a-simplex-of-sections-of-a-fibration. -/
abbrev total : TopCat.{u} := E.toRetractiveSpace.total

/-- The Serre fibration `p : E → M`.
See more: Lurie, Higher Algebra, Definition 5.5.6.2.
Catalogue: ht-def-support-of-a-simplex-of-sections-of-a-fibration. -/
abbrev proj : E.total ⟶ M := E.toRetractiveSpace.proj

/-- The distinguished section `s : M → E`.
See more: Lurie, Higher Algebra, Definition 5.5.6.2.
Catalogue: ht-def-support-of-a-simplex-of-sections-of-a-fibration. -/
abbrev sect : M ⟶ E.total := E.toRetractiveSpace.sect

/-- An `n`-simplex of sections over `M`: a map `f : |Δⁿ| × M → E` with `p ∘ f` the projection to
`M` (a commutative triangle over `M`).
See more: Lurie, Higher Algebra, Definition 5.5.6.2.
Catalogue: ht-def-support-of-a-simplex-of-sections-of-a-fibration. -/
abbrev Simplex (n : SimplexCategory) : Type u :=
  {f : C(SimplexCategory.toTop.{u}.obj n × M, E.total) // ∀ q, E.proj.hom (f q) = q.2}

variable {E} {n : SimplexCategory}

/-- `f` is trivial on `U ⊆ M`: `f|(|Δⁿ| × U)` is `|Δⁿ| × U → U ⊆ M → E` through `s`.
See more: Lurie, Higher Algebra, Definition 5.5.6.2.
Catalogue: ht-def-support-of-a-simplex-of-sections-of-a-fibration. -/
def Simplex.IsTrivialOn (f : E.Simplex n) (U : Set M) : Prop :=
  ∀ t, ∀ x ∈ U, f.1 (t, x) = E.sect.hom x

/-- The support of `f`: the smallest closed `K ⊆ M` with `f` trivial on `M ∖ K`, namely the
closure of the set of `x` with `f(t, x) ≠ s(x)` for some `t`.
See more: Lurie, Higher Algebra, Definition 5.5.6.2.
Catalogue: ht-def-support-of-a-simplex-of-sections-of-a-fibration. -/
def Simplex.support (f : E.Simplex n) : Set M :=
  closure {x | ∃ t, f.1 (t, x) ≠ E.sect.hom x}

variable (E)

/-- `Γ(U; E)`: the simplicial set whose `n`-simplices are the maps `|Δⁿ| × U → E` over `U`.
See more: Lurie, Higher Algebra, Definition 5.5.6.2.
Catalogue: ht-def-simplicial-sets-of-sections-and-of-compactly-supported-secti. -/
abbrev sections (U : Opens M) : SSet.{u} := E.toRetractiveSpace.sectionSet U

/-- `Γc(U; E)`: the `n`-simplices of `Γ(U; E)` whose support is a compact subset of `U`.
See more: Lurie, Higher Algebra, Definition 5.5.6.2.
Catalogue: ht-def-simplicial-sets-of-sections-and-of-compactly-supported-secti. -/
abbrev compactSections (U : Opens M) : SSet.{u} := E.toRetractiveSpace.sectionComplex U

/-- The inclusion `Γc(U; E) ⊆ Γ(U; E)` of simplicial sets.
See more: Lurie, Higher Algebra, Definition 5.5.6.2.
Catalogue: ht-def-simplicial-sets-of-sections-and-of-compactly-supported-secti. -/
def compactSectionsIncl (U : Opens M) : E.compactSections U ⟶ E.sections U where
  app _ := TypeCat.ofHom fun f => ⟨f.1, f.2.1⟩
  naturality _ _ _ := rfl

/-- `Γ_K(M; E)` for compact `K ⊆ M`. An `n`-simplex is a map from the pushout
`(|Δⁿ| × M) ⊔_{|Δⁿ| × (M ∖ K) × {0}} (|Δⁿ| × (M ∖ K) × [0, 1])` to `E` over `M` which is `s` on
`|Δⁿ| × (M ∖ K) × {1}`, recorded by the universal property of the pushout as a pair: a family
`f : |Δⁿ| × M → E` of sections and a homotopy `h : |Δⁿ| × (M ∖ K) × [0, 1] → E` over `M` from
`f` to `s` on `M ∖ K`.
See more: Lurie, Higher Algebra, Notation 5.5.6.13.
Catalogue: ht-not-k-m-e-sections-with-a-nullhomotopy-outside-a-compact-set. -/
def nullhomotopicSections (K : Compacts M) : SSet.{u} where
  obj n := {σ : C(SimplexCategory.toTop.{u}.obj n.unop × M, E.total) ×
      C((SimplexCategory.toTop.{u}.obj n.unop × ((K : Set M)ᶜ : Set M)) × unitInterval,
        E.total) //
    (∀ q, E.proj.hom (σ.1 q) = q.2) ∧ (∀ q, E.proj.hom (σ.2 q) = q.1.2.1) ∧
      (∀ t x, σ.2 ((t, x), 0) = σ.1 (t, x.1)) ∧ ∀ t x, σ.2 ((t, x), 1) = E.sect.hom x.1}
  map θ := TypeCat.ofHom fun σ =>
    ⟨(σ.1.1.comp ((SimplexCategory.toTop.{u}.map θ.unop).hom.prodMap (ContinuousMap.id M)),
      σ.1.2.comp (((SimplexCategory.toTop.{u}.map θ.unop).hom.prodMap (ContinuousMap.id _)).prodMap
        (ContinuousMap.id unitInterval))),
      fun _ => σ.2.1 _, fun _ => σ.2.2.1 _, fun _ _ => σ.2.2.2.1 _ _, fun _ _ => σ.2.2.2.2 _ _⟩
  map_id n := by
    ext σ q
    · exact congrArg σ.1.1 (Prod.ext
        (congrArg (fun φ => φ.hom q.1) (SimplexCategory.toTop.{u}.map_id n.unop)) rfl)
    · exact congrArg σ.1.2 (Prod.ext (Prod.ext
        (congrArg (fun φ => φ.hom q.1.1) (SimplexCategory.toTop.{u}.map_id n.unop)) rfl) rfl)
  map_comp θ θ' := by
    ext σ q
    · exact congrArg σ.1.1 (Prod.ext
        (congrArg (fun φ => φ.hom q.1) (SimplexCategory.toTop.{u}.map_comp θ'.unop θ.unop)) rfl)
    · exact congrArg σ.1.2 (Prod.ext (Prod.ext
        (congrArg (fun φ => φ.hom q.1.1) (SimplexCategory.toTop.{u}.map_comp θ'.unop θ.unop))
        rfl) rfl)

/-- `K ↦ Γ_K(M; E)` on compact subsets of `M`: for `K ⊆ L` the nullhomotopy on `M ∖ K` is
restricted to `M ∖ L`.
See more: Lurie, Higher Algebra, Notation 5.5.6.13.
Catalogue: ht-not-k-m-e-sections-with-a-nullhomotopy-outside-a-compact-set. -/
def nullhomotopicSectionsFunctor : Compacts M ⥤ SSet.{u} where
  obj K := E.nullhomotopicSections K
  map {K L} i :=
    { app _ := TypeCat.ofHom fun σ =>
        ⟨(σ.1.1, σ.1.2.comp (((ContinuousMap.id _).prodMap (ContinuousMap.inclusion
            (Set.compl_subset_compl.2 (leOfHom i)))).prodMap (ContinuousMap.id unitInterval))),
          σ.2.1, fun _ => σ.2.2.1 _, fun _ _ => σ.2.2.2.1 _ _, fun _ _ => σ.2.2.2.2 _ _⟩
      naturality _ _ _ := rfl }

/-- The compact subsets of `M` contained in `U`, a filtered poset.
See more: Lurie, Higher Algebra, Notation 5.5.6.13.
Catalogue: ht-not-k-m-e-sections-with-a-nullhomotopy-outside-a-compact-set. -/
def compactsIn (U : Opens M) : ObjectProperty (Compacts M) := fun K => (K : Set M) ⊆ U

/-- `colim_{K ⊆ U} Γ_K(M; E)`, the colimit over the compact subsets `K ⊆ U`.
See more: Lurie, Higher Algebra, Notation 5.5.6.13.
Catalogue: ht-not-k-m-e-sections-with-a-nullhomotopy-outside-a-compact-set. -/
def nullhomotopicSectionsColim (U : Opens M) : SSet.{u} :=
  colimit ((compactsIn U).ι ⋙ E.nullhomotopicSectionsFunctor)

section Hausdorff

variable [T2Space M]

/-- The extension by `s` to `|Δⁿ| × M` of an `n`-simplex of `Γc(U; E)`.
See more: Lurie, Higher Algebra, Notation 5.5.6.13.
Catalogue: ht-not-k-m-e-sections-with-a-nullhomotopy-outside-a-compact-set. -/
def extendBySection {U : Opens M} {n : SimplexCategoryᵒᵖ} (f : (E.compactSections U).obj n) :
    C(SimplexCategory.toTop.{u}.obj n.unop × M, E.total) :=
  ((E.toRetractiveSpace.sectionsFunctor.map (homOfLE le_top)).app n f).1.comp
    ((ContinuousMap.id _).prodMap ⟨fun x => ⟨x, trivial⟩, continuous_id.subtype_mk _⟩)

/-- The support in `M` of an `n`-simplex of `Γc(U; E)`, a compact subset of `U`.
See more: Lurie, Higher Algebra, Notation 5.5.6.13.
Catalogue: ht-not-k-m-e-sections-with-a-nullhomotopy-outside-a-compact-set. -/
def compactSupport {U : Opens M} {n : SimplexCategoryᵒᵖ} (f : (E.compactSections U).obj n) :
    Compacts M :=
  ⟨Subtype.val '' E.toRetractiveSpace.support U f.1, f.2.2.image continuous_subtype_val⟩

/-- The `n`-simplex of `Γ_K(M; E)`, `K` the support of `f`, given by the extension of `f` by `s`
with the constant nullhomotopy on `M ∖ K`.
See more: Lurie, Higher Algebra, Notation 5.5.6.13.
Catalogue: ht-not-k-m-e-sections-with-a-nullhomotopy-outside-a-compact-set. -/
def toNullhomotopicSections {U : Opens M} {n : SimplexCategoryᵒᵖ}
    (f : (E.compactSections U).obj n) :
    (E.nullhomotopicSections (E.compactSupport f)).obj n :=
  have hs : ∀ t, ∀ x ∉ (E.compactSupport f : Set M), E.extendBySection f (t, x) = E.sect.hom x :=
    fun t x hx => by
      by_cases hU : x ∈ U
      · refine (dif_pos hU).trans (not_not.1 fun hne => hx ⟨⟨x, hU⟩, subset_closure ⟨t, hne⟩, rfl⟩)
      · exact dif_neg hU
  ⟨(E.extendBySection f, ((E.extendBySection f).comp ((ContinuousMap.id _).prodMap
      ⟨Subtype.val, continuous_subtype_val⟩)).comp (ContinuousMap.fst)),
    fun q => ((E.toRetractiveSpace.sectionsFunctor.map (homOfLE le_top)).app n f).2.1 _,
    fun q => ((E.toRetractiveSpace.sectionsFunctor.map (homOfLE le_top)).app n f).2.1 _,
    fun _ _ => rfl, fun t x => hs t x.1 x.2⟩

/-- The canonical map `Γc(U; E) → colim_{K ⊆ U} Γ_K(M; E)`: a simplex with compact support
`K ⊆ U` is extended by `s` and given the constant nullhomotopy on `M ∖ K`.
See more: Lurie, Higher Algebra, Notation 5.5.6.13.
Catalogue: ht-not-k-m-e-sections-with-a-nullhomotopy-outside-a-compact-set. -/
def compactSectionsToColim (U : Opens M) :
    E.compactSections U ⟶ E.nullhomotopicSectionsColim U where
  app n := TypeCat.ofHom fun f =>
    (colimit.ι ((compactsIn U).ι ⋙ E.nullhomotopicSectionsFunctor)
      ⟨E.compactSupport f, by rintro _ ⟨y, -, rfl⟩; exact y.2⟩).app n
      (E.toNullhomotopicSections f)
  naturality n n' θ := by
    ext f
    let G := (compactsIn U).ι ⋙ E.nullhomotopicSectionsFunctor
    let j : (compactsIn U).FullSubcategory := ⟨E.compactSupport f, fun _ ⟨y, _, e⟩ => e ▸ y.2⟩
    let j' : (compactsIn U).FullSubcategory :=
      ⟨E.compactSupport ((E.compactSections U).map θ f), fun _ ⟨y, _, e⟩ => e ▸ y.2⟩
    have hK : E.compactSupport ((E.compactSections U).map θ f) ≤ E.compactSupport f :=
      Set.image_mono (closure_mono fun _ ⟨t, ht⟩ => ⟨_, ht⟩)
    have hw := congrArg (fun φ : G.obj j' ⟶ colimit G => φ.app n'
      (E.toNullhomotopicSections ((E.compactSections U).map θ f)))
      (colimit.w G (ObjectProperty.homMk (homOfLE hK) : j' ⟶ j))
    have hn := congrArg (fun φ => φ (E.toNullhomotopicSections f))
      ((colimit.ι G j).naturality θ)
    have key : (G.map (ObjectProperty.homMk (homOfLE hK) : j' ⟶ j)).app n'
        (E.toNullhomotopicSections ((E.compactSections U).map θ f)) =
        (G.obj j).map θ (E.toNullhomotopicSections f) := by
      apply Subtype.ext
      apply Prod.ext <;> ext q <;> rfl
    exact hw.symm.trans (Eq.trans (congrArg ((colimit.ι G j).app n') key) hn)

end Hausdorff

end SectionedSerreFibration

/-- An object of `A_U` (`k ≥ 0`, `U ⊆ M` open): a Serre fibration `p : E → U` with a section `s`
such that `E` is a relative CW complex relative to `s(U)` (`E` is built from `s(U)` by attaching
cells) and the fibres of `p` are `k`-connective (read on homotopy fibres,
`RetractiveSpace.IsConnective`). Here `k` is a free parameter, not tied to the dimension of `M`,
and `M` is any space.
See more: Lurie, Higher Algebra, Remark 5.5.6.11.
Catalogue: ht-con-simplicial-category-a-u-of-sectioned-serre-fibrations-with-k. -/
structure ConnectiveSectionedFibration {M : TopCat.{u}} (U : Opens M) (k : ℕ) extends
    SectionedSerreFibration (TopCat.of U) where
  /-- `(U, E)` is a relative CW complex, `U` embedded by `s`. -/
  relCWComplex : RelCWComplex (Set.univ : Set toSectionedSerreFibration.total)
    (Set.range toSectionedSerreFibration.sect)
  /-- The fibres of `p` are `k`-connective. -/
  isConnective : toRetractiveSpace.IsConnective k

namespace ConnectiveSectionedFibration

variable {M : TopCat.{u}} {U : Opens M} {k : ℕ}

/-- `Map_{A_U}(E, E')`: an `n`-simplex is a map `E × |Δⁿ| → E'` over `U` respecting the preferred
sections.
See more: Lurie, Higher Algebra, Remark 5.5.6.11.
Catalogue: ht-con-simplicial-category-a-u-of-sectioned-serre-fibrations-with-k. -/
def mappingSpace (E E' : ConnectiveSectionedFibration U k) : SSet.{u} where
  obj n := {f : C(E.total × SimplexCategory.toTop.{u}.obj n.unop, E'.total) //
    (∀ q, E'.proj.hom (f q) = E.proj.hom q.1) ∧ ∀ x t, f (E.sect.hom x, t) = E'.sect.hom x}
  map θ := TypeCat.ofHom fun f =>
    ⟨f.1.comp ((ContinuousMap.id _).prodMap (SimplexCategory.toTop.{u}.map θ.unop).hom),
      fun _ => f.2.1 _, fun _ _ => f.2.2 _ _⟩
  map_id n := by
    ext f q
    exact congrArg f.1 (Prod.ext rfl
      (congrArg (fun φ => φ.hom q.2) (SimplexCategory.toTop.{u}.map_id n.unop)))
  map_comp θ θ' := by
    ext f q
    exact congrArg f.1 (Prod.ext rfl
      (congrArg (fun φ => φ.hom q.2) (SimplexCategory.toTop.{u}.map_comp θ'.unop θ.unop)))

/-- The identity of `E` in `Map_{A_U}(E, E)`: in each degree the projection `E × |Δⁿ| → E`.
See more: Lurie, Higher Algebra, Remark 5.5.6.11.
Catalogue: ht-con-simplicial-category-a-u-of-sectioned-serre-fibrations-with-k. -/
def mappingId (E : ConnectiveSectionedFibration U k) : 𝟙_ SSet.{u} ⟶ E.mappingSpace E where
  app _ := TypeCat.ofHom fun _ => ⟨ContinuousMap.fst, fun _ => rfl, fun _ _ => rfl⟩
  naturality _ _ _ := rfl

/-- The composition `Map_{A_U}(E, E') × Map_{A_U}(E', E'') → Map_{A_U}(E, E'')`, degreewise
`(f, g) ↦ g ∘ (f, pr₂)`, that is `(e, t) ↦ g(f(e, t), t)`.
See more: Lurie, Higher Algebra, Remark 5.5.6.11.
Catalogue: ht-con-simplicial-category-a-u-of-sectioned-serre-fibrations-with-k. -/
def mappingComp (E E' E'' : ConnectiveSectionedFibration U k) :
    E.mappingSpace E' ⊗ E'.mappingSpace E'' ⟶ E.mappingSpace E'' where
  app _ := TypeCat.ofHom fun fg => ⟨fg.2.1.comp (fg.1.1.prodMk ContinuousMap.snd),
    fun q => (fg.2.2.1 _).trans (fg.1.2.1 q),
    fun x t => (congrArg (fun e => fg.2.1 (e, t)) (fg.1.2.2 x t)).trans (fg.2.2.2 x t)⟩
  naturality _ _ _ := rfl

/-- The simplicial category `A_U`: homs `Map_{A_U}(E, E')`, identities `mappingId` and
composition `mappingComp`.
See more: Lurie, Higher Algebra, Remark 5.5.6.11.
Catalogue: ht-con-simplicial-category-a-u-of-sectioned-serre-fibrations-with-k. -/
instance enrichedCategory : EnrichedCategory SSet.{u} (ConnectiveSectionedFibration U k) where
  Hom := mappingSpace
  id := mappingId
  comp := mappingComp
  id_comp _ _ := by
    ext n f
    rfl
  comp_id _ _ := by
    ext n f
    rfl
  assoc _ _ _ _ := by
    ext n f
    rfl

end ConnectiveSectionedFibration

end

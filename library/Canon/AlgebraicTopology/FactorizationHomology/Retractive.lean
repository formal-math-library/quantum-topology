import Canon.AlgebraicTopology.FactorizationHomology.Disk
import Canon.AlgebraicTopology.LoopSpace.Basic
import Canon.Topology.Homotopy.Puppe
import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.TopologicalSimplex
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Sets.Compacts
import Mathlib.Topology.Sets.Opens

universe u

open CategoryTheory Limits MonoidalCategory TopologicalSpace Topology Opposite

noncomputable section

/-- A retractive space over `B`: a space `X` with `p : X → B` and a section `s : B → X`,
`p ∘ s = id`; morphisms are maps over and under `B`. It is an object of `Over B` under `id_B`.
See more: Ayala–Francis, Factorization homology of topological manifolds, Definition 4.1.
See more: Ayala–Francis, Primer, Definition 4.1.
Catalogue: qt-def-retractive-space-over-b. -/
abbrev RetractiveSpace (B : TopCat.{u}) : Type (u + 1) := Under (Over.mk (𝟙 B))

namespace RetractiveSpace

variable {B : TopCat.{u}} (X : RetractiveSpace B)

/-- The total space `X`.
See more: Ayala–Francis, Factorization homology of topological manifolds, Definition 4.1.
See more: Ayala–Francis, Primer, Definition 4.1.
Catalogue: qt-def-retractive-space-over-b. -/
abbrev total : TopCat.{u} := X.right.left

/-- The retraction `p : X → B`.
See more: Ayala–Francis, Factorization homology of topological manifolds, Definition 4.1.
See more: Ayala–Francis, Primer, Definition 4.1.
Catalogue: qt-def-retractive-space-over-b. -/
abbrev proj : X.total ⟶ B := X.right.hom

/-- The distinguished section `s : B → X`.
See more: Ayala–Francis, Factorization homology of topological manifolds, Definition 4.1.
See more: Ayala–Francis, Primer, Definition 4.1.
Catalogue: qt-def-retractive-space-over-b. -/
abbrev sect : B ⟶ X.total := X.hom.left

/-- `p ∘ s = id_B`.
See more: Ayala–Francis, Factorization homology of topological manifolds, Definition 4.1.
See more: Ayala–Francis, Primer, Definition 4.1.
Catalogue: qt-def-retractive-space-over-b. -/
@[simp] lemma sect_proj : X.sect ≫ X.proj = 𝟙 B := Over.w X.hom

/-- The retractive space given by `p : E → B` and a section `s` of it.
See more: Ayala–Francis, Factorization homology of topological manifolds, Definition 4.1.
See more: Ayala–Francis, Primer, Definition 4.1.
Catalogue: qt-def-retractive-space-over-b. -/
def mk' {E : TopCat.{u}} (p : E ⟶ B) (s : B ⟶ E) (h : s ≫ p = 𝟙 B) : RetractiveSpace B :=
  Under.mk (Over.homMk (U := Over.mk (𝟙 B)) (V := Over.mk p) s h)

/-- The fibre `X_b` over `b`: the homotopy fibre `{(x, γ) | γ(0) = b, γ(1) = p x}` of the based
map `p : (X, s b) → (B, b)`, based at `(s b, const b)`. It is weakly equivalent to the point-set
fibre `p⁻¹(b)` when `p` is a Serre fibration.
See more: Ayala–Francis, Factorization homology of topological manifolds, Definition 4.1.
See more: Ayala–Francis, Primer, Definition 4.1.
Catalogue: qt-def-n-connective-retractive-space-over-b. -/
def fiber (b : B) : PointedTopCat.{u} :=
  PointedTopCat.homotopyFiber (X := PointedTopCat.of X.total (X.sect.hom b))
    (Y := PointedTopCat.of B b)
    (Under.homMk X.proj (by ext; exact congrArg (fun f : B ⟶ B => f.hom b) X.sect_proj))

/-- `X` is `n`-connective: for every `b`, `π_k(X_b)` of the homotopy fibre `X_b` of `p` over `b`
is trivial for all `k < n` (for `k = 0`: `X_b` is path connected). `n = 0` is no condition.
See more: Ayala–Francis, Factorization homology of topological manifolds, Definition 4.1.
See more: Ayala–Francis, Primer, Definition 4.1.
Catalogue: qt-def-n-connective-retractive-space-over-b. -/
def IsConnective (n : ℕ) : Prop :=
  ∀ b : B, ∀ k < n, Subsingleton (π_ k (X.fiber b).right (X.fiber b).pt)

/-- `Ωⁿ X_b`, the `n`-fold based loop space of the homotopy fibre `X_b`: up to homotopy
equivalence, the compactly supported sections over the constant map `b` on `ℝⁿ`.
See more: Ayala–Francis, Primer, p. 26, unnumbered (equation 11).
Catalogue: qt-con-n-fold-loop-space-functor-associated-to-a-retractive-space. -/
def fiberLoop (n : ℕ) (b : B) : PointedTopCat.{u} :=
  (PointedTopCat.iteratedLoop n).obj (X.fiber b)

/-- `Γ_c(M, X)`: the sections `g` of `Map_{/B}(M, X)` over `f : M → B` with `g = s ∘ f` off some
compact `K ⊆ M`, with the colimit topology over compacta: the finest one making continuous every
stage `{g over f | g = s ∘ f off K}` (compact-open subspace topology, as in `sectionsSupportedIn`).
The source's ⸢subspace⸣ is read this way: in the compact-open subspace topology supports escape
to infinity, and `Γ_c(ℝⁿ, X)` is path connected for every `X`.
See more: Ayala–Francis, Factorization homology of topological manifolds, Definition 4.2.
Catalogue: qt-def-compactly-supported-section. -/
def compactlySupportedSections {M : Type u} [TopologicalSpace M] (f : C(M, B)) : TopCat.{u} :=
  @TopCat.of {g : C(M, X.total) // (∀ m, X.proj.hom (g m) = f m) ∧
    ∃ K : Set M, IsCompact K ∧ ∀ m ∉ K, g m = X.sect.hom (f m)}
    (⨆ K : Compacts M, .coinduced (fun g : {g : C(M, X.total) //
      (∀ m, X.proj.hom (g m) = f m) ∧ ∀ m ∉ K, g m = X.sect.hom (f m)} =>
        ⟨g.1, g.2.1, K, K.isCompact, g.2.2⟩) inferInstance)

/-- `K ↦ Map_{/B}((M∖K → M), (B → X))`: sections over `f` equal to `s ∘ f` off `K`, with the
inclusions for `K ⊆ L`.
See more: Ayala–Francis, Primer, Definition 4.3.
Catalogue: qt-def-compactly-supported-sections-of-a-fibration. -/
def sectionsSupportedIn {M : Type u} [TopologicalSpace M] (f : C(M, B)) :
    Compacts M ⥤ TopCat.{u} where
  obj K := TopCat.of {g : C(M, X.total) // (∀ m, X.proj.hom (g m) = f m) ∧
    ∀ m ∉ K, g m = X.sect.hom (f m)}
  map {K L} h := TopCat.ofHom ⟨fun g => ⟨g.1, g.2.1, fun m hm =>
    g.2.2 m fun hK => hm ((leOfHom h : (K : Set M) ⊆ L) hK)⟩, continuous_subtype_val.subtype_mk _⟩

/-- `Γ_c(M, X) = colim_{K ⊆ M compact} Map_{/B}((M∖K → M), (B → X))`, a colimit in `TopCat`.
See more: Ayala–Francis, Primer, Definition 4.3.
Catalogue: qt-def-compactly-supported-sections-of-a-fibration. -/
def compactlySupportedSectionsColim {M : Type u} [TopologicalSpace M] (f : C(M, B)) :
    TopCat.{u} :=
  colimit (X.sectionsSupportedIn f)

variable {M : TopCat.{u}} (E : RetractiveSpace M)

/-- The support in `U` of a family `f : T × U → E` of sections over an open `U ⊆ M`: the
smallest closed `K ⊆ U` with `f(t, u) = s(u)` for all `t` and all `u ∉ K`.
See more: Lurie, Higher Algebra, Definition 5.5.6.2.
Catalogue: qt-def-support-of-a-section-of-a-serre-fibration-sections-and-compa. -/
def support (U : Opens M) {T : Type*} (f : T × U → E.total) : Set U :=
  closure {u | ∃ t, f (t, u) ≠ E.sect.hom u}

/-- `Γ(U; E)`: `n`-simplices are maps `|Δⁿ| × U → E` over `U`, with no condition on support.
See more: Lurie, Higher Algebra, Definition 5.5.6.2.
Catalogue: qt-def-support-of-a-section-of-a-serre-fibration-sections-and-compa. -/
abbrev sectionSet (U : Opens M) : SSet.{u} where
  obj n := {f : C(SimplexCategory.toTop.{u}.obj n.unop × U, E.total) //
    ∀ q, E.proj.hom (f q) = q.2.1}
  map θ := TypeCat.ofHom fun f => ⟨f.1.comp ((SimplexCategory.toTop.{u}.map θ.unop).hom.prodMap
    (ContinuousMap.id U)), fun _ => f.2 _⟩
  map_id n := by ext f q; exact congrArg f.1 (Prod.ext
    (congrArg (fun φ => φ.hom q.1) (SimplexCategory.toTop.{u}.map_id n.unop)) rfl)
  map_comp θ θ' := by ext f q; exact congrArg f.1 (Prod.ext
    (congrArg (fun φ => φ.hom q.1) (SimplexCategory.toTop.{u}.map_comp θ'.unop θ.unop)) rfl)

/-- `Γc(U; E)`: `n`-simplices are maps `|Δⁿ| × U → E` over `U` with compact support in `U`.
See more: Lurie, Higher Algebra, Definition 5.5.6.2.
Catalogue: qt-def-support-of-a-section-of-a-serre-fibration-sections-and-compa. -/
abbrev sectionComplex (U : Opens M) : SSet.{u} where
  obj n := {f : C(SimplexCategory.toTop.obj n.unop × U, E.total) //
    (∀ q, E.proj.hom (f q) = q.2.1) ∧ IsCompact (E.support U f)}
  map θ := TypeCat.ofHom fun f => ⟨f.1.comp ((SimplexCategory.toTop.map θ.unop).hom.prodMap
    (ContinuousMap.id U)), fun _ => f.2.1 _, f.2.2.of_isClosed_subset isClosed_closure
      (closure_mono fun _ ⟨t, ht⟩ => ⟨_, ht⟩)⟩
  map_id n := by ext f q; exact congrArg f.1 (Prod.ext
    (congrArg (fun φ => φ.hom q.1) (SimplexCategory.toTop.map_id n.unop)) rfl)
  map_comp θ θ' := by ext f q; exact congrArg f.1 (Prod.ext
    (congrArg (fun φ => φ.hom q.1) (SimplexCategory.toTop.map_comp θ'.unop θ.unop)) rfl)

variable [T2Space M]
open scoped Classical in
/-- The underlying functor of `E!` on `U(M)`: `U ↦ Γc(U; E)`, where `U ⊆ V` extends a simplex
by the section `s` off `U` (continuous since supports are compact).
See more: Lurie, Higher Algebra, Definition 5.5.6.2.
Catalogue: qt-def-support-of-a-section-of-a-serre-fibration-sections-and-compa. -/
def sectionsFunctor : Opens M ⥤ SSet.{u} where
  obj U := E.sectionComplex U
  map {U V} i :=
    { app n := TypeCat.ofHom fun f =>
        let g : SimplexCategory.toTop.obj n.unop × V → E.total := fun q =>
          if hq : q.2.1 ∈ U then f.1 (q.1, ⟨q.2.1, hq⟩) else E.sect.hom q.2.1
        have hS : IsCompact (Set.inclusion (leOfHom i) '' E.support U f.1) :=
          f.2.2.image (continuous_inclusion (leOfHom i))
        ⟨⟨g, continuous_iff_continuousAt.2 fun ⟨t, v⟩ => by
          by_cases hv : v.1 ∈ U
          · have hι := IsOpenEmbedding.prodMap
              (IsOpenEmbedding.id : IsOpenEmbedding (@id (SimplexCategory.toTop.obj n.unop)))
              (Opens.isOpenEmbedding_of_le (leOfHom i))
            have hg : g ∘ Prod.map id (Set.inclusion (leOfHom i)) = f.1 := by
              funext q
              simp only [SetLike.coe_sort_coe, Function.comp_apply, Prod.map_snd,
                Set.coe_inclusion, SetLike.coe_mem, ↓reduceDIte, Prod.map_fst, id_eq,
                Subtype.coe_eta, Prod.mk.eta, g]
            exact hι.continuousAt_iff.1 (hg ▸ f.1.continuous.continuousAt
              (x := ((t, ⟨v.1, hv⟩) : SimplexCategory.toTop.obj n.unop × U)))
          · have hK := (f.2.2.image continuous_subtype_val).isClosed
            refine (E.sect.hom.continuous.comp (continuous_subtype_val.comp
              continuous_snd)).continuousAt.congr ?_
            filter_upwards [(hK.isOpen_compl.preimage (continuous_subtype_val.comp
              continuous_snd)).mem_nhds (by
                rintro ⟨u, -, e⟩
                exact hv (show (v : M) ∈ U from (show (u : M) = v from e) ▸ u.2))] with q hq
            by_cases hq' : q.2.1 ∈ U
            · simp only [g, dif_pos hq']; by_contra hne
              exact hq ⟨⟨q.2.1, hq'⟩, subset_closure ⟨q.1, Ne.symm hne⟩, rfl⟩
            · simp only [g, dif_neg hq', Function.comp_apply]⟩,
        fun q => by
          by_cases hq : q.2.1 ∈ U <;> simp only [ContinuousMap.coe_mk, hq, ↓reduceDIte, f.2.1, g]
          exact congrArg (fun φ : M ⟶ M => φ.hom q.2.1) E.sect_proj,
        hS.of_isClosed_subset isClosed_closure (closure_minimal (by
          rintro v ⟨t, ht⟩
          by_cases hv : v.1 ∈ U
          · exact ⟨⟨v.1, hv⟩, subset_closure ⟨t, by simpa only [ne_eq, ContinuousMap.coe_mk, hv,
            ↓reduceDIte, g] using ht⟩, rfl⟩
          · exact absurd (by simp only [ContinuousMap.coe_mk, hv, ↓reduceDIte, g]) ht) hS.isClosed)⟩
      naturality _ _ _ := rfl }
  map_id U := by
    ext n f q
    simp only [SetLike.coe_mem, ↓reduceDIte, Subtype.coe_eta, Prod.mk.eta, TypeCat.hom_ofHom,
      TypeCat.Fun.toFun_apply, TypeCat.Fun.mk_apply, ContinuousMap.coe_mk, NatTrans.id_app,
      id_apply]
  map_comp {U V W} i j := by
    ext n f q
    by_cases hU : q.2.1 ∈ U
    · simp only [TypeCat.hom_ofHom, TypeCat.Fun.toFun_apply, TypeCat.Fun.mk_apply,
        ContinuousMap.coe_mk, hU, ↓reduceDIte, NatTrans.comp_app, comp_apply,
        show q.2.1 ∈ V from (leOfHom i : (U : Set M) ⊆ V) hU]
    · by_cases hV : q.2.1 ∈ V <;> simp only [TypeCat.hom_ofHom, TypeCat.Fun.toFun_apply,
        TypeCat.Fun.mk_apply, ContinuousMap.coe_mk, hU, ↓reduceDIte, NatTrans.comp_app,
        comp_apply, hV]

open scoped Classical in
/-- The multiplication of `E!` on two disjoint colours: for disjoint `U, U'` with `U ∪ U' ⊆ V`,
`Γc(U; E) × Γc(U'; E) → Γc(V; E)` glues a pair of simplices, extended by `s` off `U ∪ U'`.
See more: Lurie, Higher Algebra, Definition 5.5.6.2.
Catalogue: qt-def-support-of-a-section-of-a-serre-fibration-sections-and-compa. -/
def sectionsMul {U U' V : Opens M} (hd : Disjoint U U') (hV : U ⊔ U' ≤ V) :
    E.sectionComplex U ⊗ E.sectionComplex U' ⟶ E.sectionComplex V where
  app n := TypeCat.ofHom fun σ =>
    let g : SimplexCategory.toTop.obj n.unop × V → E.total := fun q =>
      if hq : q.2.1 ∈ U then σ.1.1 (q.1, ⟨q.2.1, hq⟩)
      else if hq' : q.2.1 ∈ U' then σ.2.1 (q.1, ⟨q.2.1, hq'⟩) else E.sect.hom q.2.1
    have hU : U ≤ V := le_sup_left.trans hV
    have hU' : U' ≤ V := le_sup_right.trans hV
    have hd' : ∀ x : M, x ∈ U' → x ∉ U := fun x h' h =>
      Set.disjoint_left.1 (Opens.coe_disjoint.2 hd) h h'
    have hS : IsCompact (Set.inclusion hU '' E.support U σ.1.1) :=
      σ.1.2.2.image (continuous_inclusion hU)
    have hS' : IsCompact (Set.inclusion hU' '' E.support U' σ.2.1) :=
      σ.2.2.2.image (continuous_inclusion hU')
    ⟨⟨g, continuous_iff_continuousAt.2 fun ⟨t, v⟩ => by
      by_cases hv : v.1 ∈ U
      · have hι := IsOpenEmbedding.prodMap
          (IsOpenEmbedding.id : IsOpenEmbedding (@id (SimplexCategory.toTop.obj n.unop)))
          (Opens.isOpenEmbedding_of_le hU)
        have hg : g ∘ Prod.map id (Set.inclusion hU) = σ.1.1 := funext fun q => dif_pos q.2.2
        exact hι.continuousAt_iff.1 (hg ▸ σ.1.1.continuous.continuousAt
          (x := ((t, ⟨v.1, hv⟩) : SimplexCategory.toTop.obj n.unop × U)))
      by_cases hv' : v.1 ∈ U'
      · have hι := IsOpenEmbedding.prodMap
          (IsOpenEmbedding.id : IsOpenEmbedding (@id (SimplexCategory.toTop.obj n.unop)))
          (Opens.isOpenEmbedding_of_le hU')
        have hg : g ∘ Prod.map id (Set.inclusion hU') = σ.2.1 := funext fun q =>
          (dif_neg (hd' _ q.2.2)).trans (dif_pos q.2.2)
        exact hι.continuousAt_iff.1 (hg ▸ σ.2.1.continuous.continuousAt
          (x := ((t, ⟨v.1, hv'⟩) : SimplexCategory.toTop.obj n.unop × U')))
      have hK := ((σ.1.2.2.image continuous_subtype_val).union
        (σ.2.2.2.image continuous_subtype_val)).isClosed
      refine (E.sect.hom.continuous.comp (continuous_subtype_val.comp
        continuous_snd)).continuousAt.congr ?_
      filter_upwards [(hK.isOpen_compl.preimage (continuous_subtype_val.comp
        continuous_snd)).mem_nhds (by
          rintro (⟨u, -, e⟩ | ⟨u, -, e⟩)
          · exact hv (show (v : M) ∈ U from (show (u : M) = v from e) ▸ u.2)
          · exact hv' (show (v : M) ∈ U' from (show (u : M) = v from e) ▸ u.2))] with q hq
      by_cases hq1 : q.2.1 ∈ U
      · simp only [g, dif_pos hq1]; by_contra hne
        exact hq (Or.inl ⟨⟨q.2.1, hq1⟩, subset_closure ⟨q.1, Ne.symm hne⟩, rfl⟩)
      by_cases hq2 : q.2.1 ∈ U'
      · simp only [g, dif_neg hq1, dif_pos hq2]; by_contra hne
        exact hq (Or.inr ⟨⟨q.2.1, hq2⟩, subset_closure ⟨q.1, Ne.symm hne⟩, rfl⟩)
      simp only [g, dif_neg hq1, dif_neg hq2, Function.comp_apply]⟩,
    fun q => by
      by_cases hq1 : q.2.1 ∈ U
      · simp only [ContinuousMap.coe_mk, g, dif_pos hq1]; exact σ.1.2.1 _
      by_cases hq2 : q.2.1 ∈ U'
      · simp only [ContinuousMap.coe_mk, g, dif_neg hq1, dif_pos hq2]; exact σ.2.2.1 _
      simp only [ContinuousMap.coe_mk, g, dif_neg hq1, dif_neg hq2]
      exact congrArg (fun φ : M ⟶ M => φ.hom q.2.1) E.sect_proj,
    (hS.union hS').of_isClosed_subset isClosed_closure (closure_minimal (by
      rintro v ⟨t, ht⟩
      by_cases hv : v.1 ∈ U
      · exact Or.inl ⟨⟨v.1, hv⟩, subset_closure ⟨t, by
          simpa only [ne_eq, ContinuousMap.coe_mk, g, dif_pos hv] using ht⟩, rfl⟩
      by_cases hv' : v.1 ∈ U'
      · exact Or.inr ⟨⟨v.1, hv'⟩, subset_closure ⟨t, by
          simpa only [ne_eq, ContinuousMap.coe_mk, g, dif_neg hv, dif_pos hv'] using ht⟩, rfl⟩
      exact absurd (by simp only [ContinuousMap.coe_mk, g, dif_neg hv, dif_neg hv']) ht)
      (hS.union hS').isClosed)⟩
  naturality _ _ _ := rfl

/-- The unit of `E!`: the unique simplex `𝟙 → Γc(∅; E)` in each degree (the empty section).
See more: Lurie, Higher Algebra, Definition 5.5.6.2.
Catalogue: qt-def-support-of-a-section-of-a-serre-fibration-sections-and-compa. -/
def sectionsUnit : 𝟙_ SSet.{u} ⟶ E.sectionComplex ⊥ :=
  have h (x : (⊥ : Opens M)) : False :=
    absurd x.2 (by rw [← SetLike.mem_coe, Opens.coe_bot]; exact fun h => h)
  { app n := TypeCat.ofHom fun _ =>
      ⟨⟨fun q => (h q.2).elim, continuous_of_const fun q => (h q.2).elim⟩,
        fun q => (h q.2).elim, Set.Subsingleton.isCompact fun x => (h x).elim⟩
    naturality _ _ _ := by ext _ q; exact (h q.2).elim }

end RetractiveSpace

/-- `Disk(M)`: open `U ⊆ M` homeomorphic to `S × ℝᵐ`, `S` finite (`S = ∅`: `U = ∅`). The
dimension `m` is a free parameter (meant to be `dim M`); `M` is any space.
See more: Lurie, Higher Algebra, Remark 5.5.6.3.
Catalogue: qt-def-the-e-m-algebra-e-associated-to-a-serre-fibration-with-secti. -/
def TopologicalSpace.Opens.IsDiskUnion {M : Type*} [TopologicalSpace M] (m : ℕ) :
    ObjectProperty (Opens M) :=
  fun U => ∃ k : ℕ, Nonempty (U ≃ₜ Fin k × (Fin m → ℝ))

namespace RetractiveSpace

variable {M : TopCat.{u}} (E : RetractiveSpace M) [T2Space M]

/-- `E^!`, as its restriction `E!|Disk(M)`, `U ↦ Γc(U; E)` on finite unions of disks, which
determines the `E_M`-algebra essentially uniquely (Lurie, HA 5.5.4.10).
See more: Lurie, Higher Algebra, Remark 5.5.6.3.
Catalogue: qt-def-the-e-m-algebra-e-associated-to-a-serre-fibration-with-secti. -/
def diskSectionsFunctor (m : ℕ) : (Opens.IsDiskUnion (M := M) m).FullSubcategory ⥤ SSet.{u} :=
  ObjectProperty.ι _ ⋙ E.sectionsFunctor

/-- The multiplication of `E!` restricted to `Disk(M)`: disjoint disk unions `U, U'` inside a disk
union `V` give `E^!(U) × E^!(U') → E^!(V)` (the unit is `sectionsUnit`, `∅` being a disk union).
See more: Lurie, Higher Algebra, Remark 5.5.6.3.
Catalogue: qt-def-the-e-m-algebra-e-associated-to-a-serre-fibration-with-secti. -/
def diskSectionsMul (m : ℕ) {U U' V : (Opens.IsDiskUnion (M := M) m).FullSubcategory}
    (hd : Disjoint U.obj U'.obj) (hV : U.obj ⊔ U'.obj ≤ V.obj) :
    E.sectionComplex U.obj ⊗ E.sectionComplex U'.obj ⟶ E.sectionComplex V.obj :=
  E.sectionsMul hd hV

end RetractiveSpace

end

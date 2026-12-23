import Canon.Topology.CWComplex.Classical.Regular
import Canon.Topology.Sheaves.LocalSystem
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.AlgebraicTopology.TopologicalSimplex
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Topology.Category.TopCat.ULift


universe u

open CategoryTheory Limits TopologicalSpace Opposite Topology SimplexCategory Simplicial

noncomputable section

namespace Topology

namespace FiniteRegularCWComplex

/-- The category `Cell` of finite regular cell complexes. A morphism `X ⟶ X'` is a continuous map
of the carriers that is injective and strong cellular: the preimage of each skeleton of `X'` is
the skeleton of `X` of the same index. Composition is composition of maps. -/
instance category : Category FiniteRegularCWComplex where
  Hom X X' :=
    {f : C(X.carrier, X'.carrier) // Function.Injective f ∧
      ∀ n : ℕ, f ⁻¹' ((↑) ⁻¹' X'.skeletonLT n) = (↑) ⁻¹' X.skeletonLT n}
  id _ := ⟨ContinuousMap.id _, Function.injective_id, fun _ => rfl⟩
  comp f g := ⟨g.1.comp f.1, g.2.1.comp f.2.1, fun n => by
    rw [ContinuousMap.coe_comp, Set.preimage_comp, g.2.2 n, f.2.2 n]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The underlying space of a finite regular cell complex, as a functor from the category `Cell`
to topological spaces: a complex goes to its carrier, a subspace of `ℝᵈ`, lifted to the universe
`u`, and a morphism goes to its underlying continuous map.

Convention: the category `Cell` is the source of this functor (objects: the complexes; morphisms: the injective continuous strong cellular maps, composed as maps); the functor only names its underlying spaces and maps, which `Cell` already has. -/
def toTop : FiniteRegularCWComplex ⥤ TopCat.{u} where
  obj X := TopCat.of (ULift.{u} X.carrier)
  map f := TopCat.ofHom ⟨fun x => ⟨f.1 x.down⟩,
    continuous_uliftUp.comp (f.1.continuous.comp continuous_uliftDown)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The skeleton `X_{n-1}` of a complex as a subset of its underlying space: the points that lie
in `X.skeletonLT n`, the union of the cells of dimension `< n` recorded in the complex. -/
def skeletonLTSet (X : FiniteRegularCWComplex) (n : ℕ) : Set (toTop.{u}.obj X) :=
  {x | (x.down : Fin X.ambientDim → ℝ) ∈ X.skeletonLT n}

end FiniteRegularCWComplex

end Topology

namespace TopCat

/-- The category `Cell_Y` of finite regular cell complexes over the space `Y`. An object is a
finite regular cell complex `X` with a continuous map `f : X → Y`. A morphism from `(X, f)` to
`(X', f')` is a morphism `g : X ↪ X'` of `Cell`, an injective strong cellular map, with
`f' ∘ g = f`. Composition and identities are those of the underlying maps.

Convention: a finite regular cell complex is a subset of some `ℝᵈ` with its skeleta recorded (`FiniteRegularCWComplex.skeletonLT`); strong cellular maps are read on these recorded skeleta, so neither the objects nor the morphisms depend on a choice of cell structure. -/
abbrev CellOver (Y : TopCat.{u}) := CostructuredArrow FiniteRegularCWComplex.toTop.{u} Y

namespace Sheaf

variable {K : Type u} [Field K] {Y : TopCat.{u}} (E : Y.Sheaf (ModuleCat.{u} K))

/-- The sections over `T` of the pullback of the sheaf `E` along `σ : T → Y`, as a submodule of
the families `s` with `s t` in the stalk of `E` at `σ t`: the span of the families that near
every point of `T` are the germs, at the points `σ t'`, of one section of `E` over an open
subset of `Y`.

Convention: for `σ` a singular simplex this is the source's `Γ(Δ_n, σ*E ⊗ ω_n)`: the orientation line `ω_n` is trivialised by the standard orientation of `Δ_n`, that of its ordered vertices, and not written; the boundary of `singularChainComplex` then carries the sign `(-1)^j` of the `j`-th face. -/
def pullbackSections {T : Type*} [TopologicalSpace T] (σ : C(T, Y)) :
    Submodule K (∀ t, E.presheaf.stalk (σ t)) :=
  Submodule.span K {s | ∀ t, ∃ (U : Opens Y) (u : E.presheaf.obj (op U)), ∃ W ∈ 𝓝 t,
    ∀ t' ∈ W, ∃ h : σ t' ∈ U, s t' = (E.presheaf.germ U (σ t') h).hom u}

private lemma pullbackSections.map_proj_le {T T' : Type*} [TopologicalSpace T]
    [TopologicalSpace T'] (σ : C(T, Y)) (g : C(T', T)) :
    Submodule.map (LinearMap.pi fun t' => LinearMap.proj (g t') :
        (∀ t, E.presheaf.stalk (σ t)) →ₗ[K] ∀ t', E.presheaf.stalk (σ (g t')))
      (E.pullbackSections σ) ≤ E.pullbackSections (σ.comp g) := by
  unfold pullbackSections
  rw [Submodule.map_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨s, hs, rfl⟩
  have hs' : ∀ t, ∃ (U : Opens Y) (u : E.presheaf.obj (op U)), ∃ W ∈ 𝓝 t,
      ∀ t' ∈ W, ∃ h : σ t' ∈ U, s t' = (E.presheaf.germ U (σ t') h).hom u := hs
  show ∀ t', _
  intro t'
  obtain ⟨U, v, W, hW, h⟩ := hs' (g t')
  exact ⟨U, v, g ⁻¹' W, g.continuous.continuousAt.preimage_mem_nhds hW,
    fun t'' ht'' => h _ ht''⟩

/-- Restriction of sections of a pullback along a continuous map `g : T' → T`: the family `s`
over `T` goes to the family `t' ↦ s (g t')` over `T'`, a section of the pullback of `E` along
`σ ∘ g`.

Convention: for `g` the `j`-th face of `Δ_n` this is the source's `s ↦ s|_face`, with `ω_n` and `ω_{n-1}` trivialised by the standard orientations; the outward-normal identification of `δ_j*ω_n` with `ω_{n-1}` is then the sign `(-1)^j`, which the boundary of `singularChainComplex` carries. -/
def pullbackSections.restrict {T T' : Type*} [TopologicalSpace T] [TopologicalSpace T']
    (σ : C(T, Y)) (g : C(T', T)) :
    E.pullbackSections σ →ₗ[K] E.pullbackSections (σ.comp g) :=
  LinearMap.codRestrict _ ((LinearMap.pi fun t' => LinearMap.proj (g t')).comp
    (E.pullbackSections σ).subtype) fun c =>
    pullbackSections.map_proj_le E σ g ⟨c.1, c.2, rfl⟩

variable {Y' : TopCat.{u}}

namespace HomOver

variable {E} {E' : Y'.Sheaf (ModuleCat.{u} K)} {f : Y ⟶ Y'}

private lemma map_stalkMap_le (g : E.HomOver E' f) {T : Type*} [TopologicalSpace T]
    (σ : C(T, Y)) :
    Submodule.map (LinearMap.pi fun t => (g.stalkMap (σ t)).comp (LinearMap.proj t) :
        (∀ t, E.presheaf.stalk (σ t)) →ₗ[K] ∀ t, E'.presheaf.stalk (f (σ t)))
      (E.pullbackSections σ) ≤ E'.pullbackSections (f.hom.comp σ) := by
  unfold pullbackSections
  rw [Submodule.map_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨s, hs, rfl⟩
  have hs' : ∀ t, ∃ (U : Opens Y) (u : E.presheaf.obj (op U)), ∃ W ∈ 𝓝 t,
      ∀ t' ∈ W, ∃ h : σ t' ∈ U, s t' = (E.presheaf.germ U (σ t') h).hom u := hs
  show ∀ t, _
  intro t
  obtain ⟨U, u, W, hW, h⟩ := hs' t
  obtain ⟨hU, -⟩ := h t (mem_of_mem_nhds hW)
  obtain ⟨V, v, W', hW', h'⟩ := g.locallyInduced U u (σ t) hU
  refine ⟨V, v, W ∩ σ ⁻¹' W',
    Filter.inter_mem hW (σ.continuous.continuousAt.preimage_mem_nhds hW'), ?_⟩
  rintro t' ⟨ht'W, ht'W'⟩
  obtain ⟨hU', e⟩ := h t' ht'W
  obtain ⟨_, hV, e'⟩ := h' (σ t') ht'W'
  refine ⟨hV, ?_⟩
  change g.stalkMap (σ t') (s t') = _
  rw [e]
  exact e'

/-- The map on sections of pullbacks induced by a morphism `g` of sheaves over a continuous map
`f : Y → Y'`: a family `s` of germs of `E` along `σ` goes to the family `t ↦ g (s t)` of germs
of `E'` along `f ∘ σ`, where `g` acts on the stalk at `σ t` by its map of stalks. -/
def mapSections (g : E.HomOver E' f) {T : Type*} [TopologicalSpace T] (σ : C(T, Y)) :
    E.pullbackSections σ →ₗ[K] E'.pullbackSections (f.hom.comp σ) :=
  LinearMap.codRestrict _ ((LinearMap.pi fun t => (g.stalkMap (σ t)).comp (LinearMap.proj t) :
      (∀ t, E.presheaf.stalk (σ t)) →ₗ[K] ∀ t, E'.presheaf.stalk (f (σ t))).comp
    (E.pullbackSections σ).subtype) fun c => g.map_stalkMap_le σ ⟨c.1, c.2, rfl⟩

end HomOver

variable {Z : TopCat.{u}} (φ : Z ⟶ Y)

/-- A singular `n`-simplex of the space `Z` over `Y`: a continuous map from the standard
`n`-simplex to `Z` together with its composite with `φ : Z → Y`, the map along which the
coefficients are pulled back. -/
abbrev SingularSimplex (n : SimplexCategory) :=
  {p : C(toTop₀.obj n, Z) × C(toTop₀.obj n, Y) // φ.hom.comp p.1 = p.2}

variable {φ} in
private lemma SingularSimplex.comp_restrict {n m : SimplexCategory} (p : SingularSimplex φ n)
    (g : C(toTop₀.obj m, toTop₀.obj n)) : φ.hom.comp (p.1.1.comp g) = p.1.2.comp g :=
  congrArg (fun τ => τ.comp g) p.2

variable {φ} in
/-- The composite of a singular simplex with a continuous map `g` from the standard `m`-simplex
to the standard `n`-simplex. For the inclusion of a face this is a face of the simplex. -/
def SingularSimplex.restrict {n m : SimplexCategory} (p : SingularSimplex φ n)
    (g : C(toTop₀.obj m, toTop₀.obj n)) : SingularSimplex φ m :=
  ⟨(p.1.1.comp g, p.1.2.comp g), SingularSimplex.comp_restrict p g⟩

/-- The singular `n`-chains of `Z` with coefficients in `E` along `φ : Z → Y`: the direct sum,
over the singular `n`-simplices `p`, of the sections of the pullback of `E` along `p`; a chain is
a finitely supported family of such sections.

Convention: the summand of a simplex `f` is `Γ(Δ_n, f*E)`: the source's factor `ω_n` is trivialised by the standard orientation of `Δ_n`, that of its ordered vertices, and the boundary-orientation rule becomes the sign `(-1)^j` of the `j`-th face in `singularChainComplex`. The source's case is `Z = Y`. -/
abbrev singularChains (n : SimplexCategory) :=
  Π₀ p : SingularSimplex φ n, E.pullbackSections p.1.2

variable {E φ} in
open scoped Classical in
/-- The linear map of singular chains given by a map `F` of singular simplices and, for each
simplex `p`, a linear map `g p` from the sections over `p` to the sections over `F p`: the
generator `(p, s)` goes to `(F p, g p s)`. -/
def singularChainsMap {Z' : TopCat.{u}} {E' : Y'.Sheaf (ModuleCat.{u} K)} {φ' : Z' ⟶ Y'}
    {n m : SimplexCategory} (F : SingularSimplex φ n → SingularSimplex φ' m)
    (g : ∀ p : SingularSimplex φ n,
      E.pullbackSections p.1.2 →ₗ[K] E'.pullbackSections (F p).1.2) :
    (Π₀ p : SingularSimplex φ n, E.pullbackSections p.1.2) →ₗ[K]
      Π₀ q : SingularSimplex φ' m, E'.pullbackSections q.1.2 :=
  @DFinsupp.lsum _ K K _ _ _ _ _ _ _ _ _ _ (smulCommClass_self K _) fun p =>
      (DFinsupp.lsingle (R := K)
        (M := fun q : SingularSimplex φ' m => E'.pullbackSections q.1.2) (F p)).comp (g p)


open scoped Classical in
private lemma singularChainsMap_single {Z' : TopCat.{u}} {E' : Y'.Sheaf (ModuleCat.{u} K)}
    {φ' : Z' ⟶ Y'} {n m : SimplexCategory} (F : SingularSimplex φ n → SingularSimplex φ' m)
    (g : ∀ p : SingularSimplex φ n,
      E.pullbackSections p.1.2 →ₗ[K] E'.pullbackSections (F p).1.2)
    (p : SingularSimplex φ n) (s : E.pullbackSections p.1.2) :
    singularChainsMap F g (DFinsupp.single p s) = DFinsupp.single (F p) (g p s) := by
  simp only [singularChainsMap, DFinsupp.lsum_single, LinearMap.comp_apply,
    DFinsupp.lsingle_apply]

open scoped Classical in
private lemma singularChainsMap_single_apply_of_injective {Z' : TopCat.{u}}
    {E' : Y'.Sheaf (ModuleCat.{u} K)} {φ' : Z' ⟶ Y'} {n m : SimplexCategory}
    (F : SingularSimplex φ n → SingularSimplex φ' m) (hF : Function.Injective F)
    (g : ∀ p : SingularSimplex φ n,
      E.pullbackSections p.1.2 →ₗ[K] E'.pullbackSections (F p).1.2)
    (p q : SingularSimplex φ n) (s : E.pullbackSections q.1.2) :
    (DFinsupp.single (F q) (g q s) : E'.singularChains φ' m) (F p) =
      g p ((DFinsupp.single q s : E.singularChains φ n) p) := by
  by_cases hqp : q = p
  · subst hqp
    rw [DFinsupp.single_eq_same, DFinsupp.single_eq_same]
  · rw [DFinsupp.single_eq_of_ne (hF.ne (Ne.symm hqp)), DFinsupp.single_eq_of_ne (Ne.symm hqp),
      map_zero]

open scoped Classical in
private lemma singularChainsMap_apply_of_injective {Z' : TopCat.{u}}
    {E' : Y'.Sheaf (ModuleCat.{u} K)} {φ' : Z' ⟶ Y'} {n m : SimplexCategory}
    (F : SingularSimplex φ n → SingularSimplex φ' m) (hF : Function.Injective F)
    (g : ∀ p : SingularSimplex φ n,
      E.pullbackSections p.1.2 →ₗ[K] E'.pullbackSections (F p).1.2)
    (c : E.singularChains φ n) (p : SingularSimplex φ n) :
    singularChainsMap F g c (F p) = g p (c p) := by
  have key : (DFinsupp.lapply (R := K)
      (M := fun q : SingularSimplex φ' m => E'.pullbackSections q.1.2) (F p)).comp
        (singularChainsMap F g) = (g p).comp (DFinsupp.lapply (R := K)
      (M := fun q : SingularSimplex φ n => E.pullbackSections q.1.2) p) :=
    DFinsupp.lhom_ext fun q s => (congrArg (fun x : E'.singularChains φ' m => x (F p))
      (singularChainsMap_single E φ F g q s)).trans
      (singularChainsMap_single_apply_of_injective E φ F hF g p q s)
  exact LinearMap.congr_fun key c

open scoped Classical in
private lemma singularChainsMap_restrict_single {n m : SimplexCategory} (a : m ⟶ n)
    (p : SingularSimplex φ n) (s : E.pullbackSections p.1.2) :
    singularChainsMap (E' := E) (φ' := φ) (fun p : SingularSimplex φ n =>
        p.restrict (toTop₀.map a).hom)
      (fun p => pullbackSections.restrict E p.1.2 (toTop₀.map a).hom) (DFinsupp.single p s) =
      DFinsupp.single (p.restrict (toTop₀.map a).hom)
        (pullbackSections.restrict E p.1.2 (toTop₀.map a).hom s) :=
  singularChainsMap_single E φ _ _ p s

open scoped Classical in
private lemma singularChainsMap_restrict_id (n : SimplexCategory) :
    singularChainsMap (E' := E) (φ' := φ) (fun p : SingularSimplex φ n =>
        p.restrict (toTop₀.map (𝟙 n)).hom)
      (fun p => pullbackSections.restrict E p.1.2 (toTop₀.map (𝟙 n)).hom) = LinearMap.id := by
  refine DFinsupp.lhom_ext fun p s => ?_
  rw [singularChainsMap_restrict_single, LinearMap.id_apply]
  have h : (toTop₀.map (𝟙 n)).hom = ContinuousMap.id _ :=
    congrArg TopCat.Hom.hom (CategoryTheory.Functor.map_id (toTop₀ : SimplexCategory ⥤ TopCat) n)
  rw [h]
  rfl

open scoped Classical in
private lemma singularChainsMap_restrict_comp {n m l : SimplexCategory} (a : m ⟶ n)
    (b : l ⟶ m) :
    singularChainsMap (E' := E) (φ' := φ) (fun p : SingularSimplex φ n =>
        p.restrict (toTop₀.map (b ≫ a)).hom)
      (fun p => pullbackSections.restrict E p.1.2 (toTop₀.map (b ≫ a)).hom) =
    (singularChainsMap (E' := E) (φ' := φ) (fun p : SingularSimplex φ m =>
        p.restrict (toTop₀.map b).hom)
      (fun p => pullbackSections.restrict E p.1.2 (toTop₀.map b).hom)).comp
    (singularChainsMap (E' := E) (φ' := φ) (fun p : SingularSimplex φ n =>
        p.restrict (toTop₀.map a).hom)
      (fun p => pullbackSections.restrict E p.1.2 (toTop₀.map a).hom)) := by
  refine DFinsupp.lhom_ext fun p s => ?_
  rw [LinearMap.comp_apply, singularChainsMap_restrict_single,
    singularChainsMap_restrict_single E φ a p s]
  refine Eq.trans ?_ (singularChainsMap_restrict_single E φ b (p.restrict (toTop₀.map a).hom)
    (pullbackSections.restrict E p.1.2 (toTop₀.map a).hom s)).symm
  have h : (toTop₀.map (b ≫ a)).hom = (toTop₀.map a).hom.comp (toTop₀.map b).hom :=
    congrArg TopCat.Hom.hom
      (CategoryTheory.Functor.map_comp (toTop₀ : SimplexCategory ⥤ TopCat) b a)
  rw [h]
  rfl


/-- The simplicial module of singular chains of `Z` with coefficients in `E` along `φ : Z → Y`:
in degree `n` the singular `n`-chains. A map `θ` of the simplex category sends the generator
`(p, s)` to the simplex `p` composed with the map of standard simplices of `θ`, with the section
`s` restricted along that map. -/
def singularSimplicialModule : SimplicialObject (ModuleCat.{u} K) where
  obj n := ModuleCat.of K (E.singularChains φ n.unop)
  map θ := ModuleCat.ofHom (singularChainsMap (E' := E) (φ' := φ)
    (fun p : SingularSimplex φ _ => p.restrict (toTop₀.map θ.unop).hom)
    (fun p => pullbackSections.restrict E p.1.2 (toTop₀.map θ.unop).hom))
  map_id n := ModuleCat.hom_ext (singularChainsMap_restrict_id E φ n.unop)
  map_comp θ ψ := ModuleCat.hom_ext (singularChainsMap_restrict_comp E φ θ.unop ψ.unop)

/-- The complex of singular chains of `Z` with coefficients in `E` along `φ : Z → Y`: the
alternating face map complex of the simplicial module of singular chains, whose boundary is the
alternating sum `∑ᵢ (-1)ⁱ dᵢ` of the face maps.

Convention: `ω_n` is trivialised by the standard orientation of `Δ_n`; an outward normal followed by the standard orientation of the `j`-th face is `(-1)^j` times it, so the source's `∂(f, s) = Σ_j (f∘δ_j, s|_face)` reads `Σ_j (-1)^j (f∘δ_j, s|_face)` here. The source's case is `Z = Y`, `φ` the identity. -/
def singularChainComplex : ChainComplex (ModuleCat.{u} K) ℕ :=
  (AlgebraicTopology.alternatingFaceMapComplex _).obj (E.singularSimplicialModule φ)

/-- The singular homology `H_n(Y; E)` of the space `Y` with coefficients in the sheaf `E`: the
homology in degree `n` of the complex of singular chains of `Y`. -/
def singularHomology (n : ℕ) : ModuleCat.{u} K :=
  (E.singularChainComplex (𝟙 Y)).homology n

variable {E φ} {E' : Y'.Sheaf (ModuleCat.{u} K)} {f : Y ⟶ Y'} {Z' : TopCat.{u}} {φ' : Z' ⟶ Y'}

private lemma SingularSimplex.comp_map {n : SimplexCategory} (p : SingularSimplex φ n)
    (G : Z ⟶ Z') (w : G ≫ φ' = φ ≫ f) : φ'.hom.comp (G.hom.comp p.1.1) = f.hom.comp p.1.2 :=
  (congrArg (fun h : Z ⟶ Y' => h.hom.comp p.1.1) w).trans (congrArg f.hom.comp p.2)

/-- The image of a singular simplex of `Z` over `Y` under a continuous map `G : Z → Z'` lying over
`f : Y → Y'`: the simplex `G ∘ p` of `Z'`, with the composite to `Y'`. -/
def SingularSimplex.map {n : SimplexCategory} (p : SingularSimplex φ n) (G : Z ⟶ Z')
    (w : G ≫ φ' = φ ≫ f) : SingularSimplex φ' n :=
  ⟨(G.hom.comp p.1.1, f.hom.comp p.1.2), SingularSimplex.comp_map p G w⟩

variable (E E' φ φ')


open scoped Classical in
private lemma singularChainsMap_map_single (G : Z ⟶ Z') (g : E.HomOver E' f)
    (w : G ≫ φ' = φ ≫ f) {m : SimplexCategory} (p : SingularSimplex φ m)
    (s : E.pullbackSections p.1.2) :
    singularChainsMap (fun p : SingularSimplex φ m => p.map G w)
      (fun p => g.mapSections p.1.2) (DFinsupp.single p s) =
      DFinsupp.single (p.map G w) (g.mapSections p.1.2 s) :=
  singularChainsMap_single E φ _ _ p s

open scoped Classical in
private lemma single_map_restrict (G : Z ⟶ Z') (g : E.HomOver E' f) (w : G ≫ φ' = φ ≫ f)
    {m m' : SimplexCategory} (θ : C(toTop₀.obj m', toTop₀.obj m)) (p : SingularSimplex φ m)
    (s : E.pullbackSections p.1.2) :
    (DFinsupp.single ((p.restrict θ).map G w)
        (g.mapSections (p.restrict θ).1.2 (pullbackSections.restrict E p.1.2 θ s)) :
      E'.singularChains φ' m') =
      DFinsupp.single ((p.map G w).restrict θ)
        (pullbackSections.restrict E' (p.map G w).1.2 θ (g.mapSections p.1.2 s)) :=
  rfl

open scoped Classical in
private lemma singularChainsMap_map_restrict (G : Z ⟶ Z') (g : E.HomOver E' f)
    (w : G ≫ φ' = φ ≫ f) {m m' : SimplexCategory} (a : m' ⟶ m) :
    (singularChainsMap (fun p : SingularSimplex φ m' => p.map G w)
        (fun p => g.mapSections p.1.2)).comp
      (singularChainsMap (E' := E) (φ' := φ) (fun p : SingularSimplex φ m =>
          p.restrict (toTop₀.map a).hom)
        (fun p => pullbackSections.restrict E p.1.2 (toTop₀.map a).hom)) =
    (singularChainsMap (E' := E') (φ' := φ') (fun p : SingularSimplex φ' m =>
          p.restrict (toTop₀.map a).hom)
        (fun p => pullbackSections.restrict E' p.1.2 (toTop₀.map a).hom)).comp
      (singularChainsMap (fun p : SingularSimplex φ m => p.map G w)
        (fun p => g.mapSections p.1.2)) := by
  refine DFinsupp.lhom_ext fun p s => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, singularChainsMap_restrict_single,
    singularChainsMap_map_single E φ E' φ' G g w p s]
  exact (singularChainsMap_map_single E φ E' φ' G g w (p.restrict (toTop₀.map a).hom)
    (pullbackSections.restrict E p.1.2 (toTop₀.map a).hom s)).trans
    ((single_map_restrict E φ E' φ' G g w (toTop₀.map a).hom p s).trans
    (singularChainsMap_restrict_single E' φ' a (p.map G w) (g.mapSections p.1.2 s)).symm)


/-- The map of simplicial modules of singular chains induced by a continuous map `G : Z → Z'` over
`f : Y → Y'` and a morphism `g` of sheaves over `f`: the generator `(p, s)` goes to
`(G ∘ p, g(s))`.

Convention: the part of the source's functor `C^cell_*(-, E)` that acts on singular chains: a map `G` of spaces over `f` and a map `g` of coefficients send the generator `(p, s)` to `(G ∘ p, g(s))`; the functor's action on a morphism of `Cell_Y` is induced by it on the relative homology of the skeleta. -/
def mapSimplicial (G : Z ⟶ Z') (g : E.HomOver E' f) (w : G ≫ φ' = φ ≫ f) :
    E.singularSimplicialModule φ ⟶ E'.singularSimplicialModule φ' where
  app n := ModuleCat.ofHom (singularChainsMap
    (fun p : SingularSimplex φ n.unop => p.map G w) (fun p => g.mapSections p.1.2))
  naturality _ _ θ :=
    ModuleCat.hom_ext (singularChainsMap_map_restrict E φ E' φ' G g w θ.unop)

/-- The chain map of complexes of singular chains induced by a continuous map `G : Z → Z'` over
`f : Y → Y'` and a morphism `g` of sheaves over `f`: in each degree the generator `(p, s)` goes
to `(G ∘ p, g(s))`.

Convention: the chain map of singular chains from which the functoriality of the source's `C^cell_*(-, E)` is induced: for a morphism `X → X'` of `Cell_Y` the map of `C^cell_n = H_n(X_n, X_{n-1})` is induced by it on the skeleta (`cellularChainFunctor`). The base and the coefficients may vary too. -/
def mapChainMap (G : Z ⟶ Z') (g : E.HomOver E' f) (w : G ≫ φ' = φ ≫ f) :
    E.singularChainComplex φ ⟶ E'.singularChainComplex φ' :=
  (AlgebraicTopology.alternatingFaceMapComplex _).map (mapSimplicial E φ E' φ' G g w)


open scoped Classical in
lemma mapChainMap_single (G : Z ⟶ Z') (g : E.HomOver E' f) (w : G ≫ φ' = φ ≫ f)
    {n : ℕ} (p : SingularSimplex φ ⦋n⦌) (s : E.pullbackSections p.1.2) :
    ((mapChainMap E φ E' φ' G g w).f n).hom (DFinsupp.single p s) =
      DFinsupp.single (p.map G w) (g.mapSections p.1.2 s) :=
  singularChainsMap_single E φ (fun q : SingularSimplex φ ⦋n⦌ => q.map G w)
    (fun q => g.mapSections q.1.2) p s

open scoped Classical in
lemma mapChainMap_comp {Y'' Z'' : TopCat.{u}} (E'' : Y''.Sheaf (ModuleCat.{u} K))
    (φ'' : Z'' ⟶ Y'') {f' : Y' ⟶ Y''} (G : Z ⟶ Z') (G' : Z' ⟶ Z'') (g : E.HomOver E' f)
    (g' : E'.HomOver E'' f') (g'' : E.HomOver E'' (f ≫ f')) (w : G ≫ φ' = φ ≫ f)
    (w' : G' ≫ φ'' = φ' ≫ f') (w'' : (G ≫ G') ≫ φ'' = φ ≫ f ≫ f')
    (hg : ∀ y x, g'.stalkMap (f y) (g.stalkMap y x) = g''.stalkMap y x) :
    mapChainMap E φ E' φ' G g w ≫ mapChainMap E' φ' E'' φ'' G' g' w' =
      mapChainMap E φ E'' φ'' (G ≫ G') g'' w'' := by
  refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext
    (DFinsupp.lhom_ext' fun p => LinearMap.ext fun s => ?_)
  change ((mapChainMap E' φ' E'' φ'' G' g' w').f n).hom
    (((mapChainMap E φ E' φ' G g w).f n).hom (DFinsupp.single p s)) =
      ((mapChainMap E φ E'' φ'' (G ≫ G') g'' w'').f n).hom (DFinsupp.single p s)
  refine (congrArg _ (mapChainMap_single E φ E' φ' G g w p s)).trans ?_
  refine (mapChainMap_single E' φ' E'' φ'' G' g' w' _ _).trans ?_
  refine Eq.trans ?_ (mapChainMap_single E φ E'' φ'' _ g'' w'' p s).symm
  exact congrArg (DFinsupp.single _) (Subtype.ext (funext fun t => hg _ _))

open scoped Classical in
lemma mapChainMap_id (w : 𝟙 Z ≫ φ = φ ≫ 𝟙 Y) :
    mapChainMap E φ E φ (𝟙 Z) (HomOver.id E) w = 𝟙 _ := by
  refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext
    (DFinsupp.lhom_ext' fun p => LinearMap.ext fun s => ?_)
  exact mapChainMap_single E φ E φ _ _ w p s

private lemma mapChainMap_congr {G G' : Z ⟶ Z'} (h : G = G') (g : E.HomOver E' f)
    (w : G ≫ φ' = φ ≫ f) (w' : G' ≫ φ' = φ ≫ f) :
    mapChainMap E φ E' φ' G g w = mapChainMap E φ E' φ' G' g w' := by
  subst h; rfl

private lemma singularSimplex_map_injective {φ₁ : Z' ⟶ Y} (G : Z ⟶ Z')
    (hG : Function.Injective G) (w : G ≫ φ₁ = φ ≫ 𝟙 Y) (n : SimplexCategory) :
    Function.Injective fun q : SingularSimplex φ n => q.map G w := fun _ _ h =>
  Subtype.ext (Prod.ext
    (ContinuousMap.ext fun t => hG (congrArg (fun r : SingularSimplex φ₁ n => r.1.1 t) h))
    (congrArg (fun r : SingularSimplex φ₁ n => r.1.2) h))

private lemma mapChainMap_injective {φ₁ : Z' ⟶ Y} (G : Z ⟶ Z')
    (hG : Function.Injective G) (w : G ≫ φ₁ = φ ≫ 𝟙 Y) (n : ℕ) :
    Function.Injective ((mapChainMap E φ E φ₁ G (HomOver.id E) w).f n).hom := fun a b hab =>
  DFinsupp.ext fun p =>
    (singularChainsMap_apply_of_injective E φ _ (singularSimplex_map_injective φ G hG w ⦋n⦌)
      (fun q => (HomOver.id E).mapSections q.1.2) a p).symm.trans
    ((congrArg (fun x : E.singularChains φ₁ ⦋n⦌ => x (p.map G w)) hab).trans
    (singularChainsMap_apply_of_injective E φ _ (singularSimplex_map_injective φ G hG w ⦋n⦌)
      (fun q => (HomOver.id E).mapSections q.1.2) b p))


variable {E'}

/-- The chain map of complexes of singular chains with coefficients in `E` induced by a continuous
map `G : Z → Z'` of spaces over `Y`: the generator `(p, s)` goes to `(G ∘ p, s)`. -/
def singularPushMap {φ' : Z' ⟶ Y} (G : Z ⟶ Z') (hG : G ≫ φ' = φ) :
    E.singularChainComplex φ ⟶ E.singularChainComplex φ' :=
  mapChainMap E φ E φ' G (HomOver.id E) (hG.trans (Category.comp_id φ).symm)

/-- The inclusion of a subset of `Z`, with the subspace topology, as a continuous map. -/
def subsetInclusion (A : Set Z) : TopCat.of A ⟶ Z :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The complex of singular chains of the subspace `A` of `Z`, with coefficients in `E` along the
restriction of `φ : Z → Y` to `A`. -/
def subsetChainComplex (A : Set Z) : ChainComplex (ModuleCat.{u} K) ℕ :=
  E.singularChainComplex (subsetInclusion A ≫ φ)

/-- The chain map from the singular chains of `A` to those of `B` induced by the inclusion of the
subspaces `A ⊆ B` of `Z`. -/
def subsetChainMap {A B : Set Z} (h : A ⊆ B) :
    E.subsetChainComplex φ A ⟶ E.subsetChainComplex φ B :=
  E.singularPushMap (subsetInclusion A ≫ φ)
    (TopCat.ofHom ⟨Set.inclusion h, continuous_inclusion h⟩) rfl

/-- The complex of relative singular chains of the pair `(B, A)` of subspaces of `Z`: the
cokernel of the inclusion of the chains of `A` into the chains of `B`. -/
def relChainComplex {A B : Set Z} (h : A ⊆ B) : ChainComplex (ModuleCat.{u} K) ℕ :=
  cokernel (E.subsetChainMap φ h)

/-- The relative singular homology `H_n(B, A; E)` of a pair `A ⊆ B` of subspaces of `Z`, with
coefficients in `E` along `φ : Z → Y`: the homology of the complex of relative chains. -/
def relHomology (B A : Set Z) (h : A ⊆ B) (n : ℕ) : ModuleCat.{u} K :=
  (E.relChainComplex φ h).homology n

/-- The short complex of chain complexes of a pair `A ⊆ B`: the chains of `A`, the chains of `B`
and the relative chains, with the inclusion and the quotient map. -/
def pairShortComplex {A B : Set Z} (h : A ⊆ B) :
    ShortComplex (ChainComplex (ModuleCat.{u} K) ℕ) :=
  ShortComplex.mk (E.subsetChainMap φ h) (cokernel.π _) (cokernel.condition _)


private theorem shortExact_pairShortComplex {A B : Set Z} (h : A ⊆ B) :
    (E.pairShortComplex φ h).ShortExact := by
  refine ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _
    (cokernelIsCokernel _)) (HomologicalComplex.mono_of_mono_f _ fun n => ?_)
    (epi_of_isColimit_cofork (colimit.isColimit _))
  exact (ModuleCat.mono_iff_injective _).2 (mapChainMap_injective E _
    (TopCat.ofHom ⟨Set.inclusion h, continuous_inclusion h⟩) (Set.inclusion_injective h) _ n)


/-- The connecting map `H_{n+1}(B, A; E) → H_n(A; E)` of the long exact sequence of the pair
`A ⊆ B`: the connecting homomorphism of the short exact sequence of chains of `A`, chains of `B`
and relative chains.

Convention: the third map of the source's long exact sequence, for any pair `A ⊆ B` of subspaces of a space `Z` over `Y` (the source: `B = Z = Y`, `A = Y'`): the connecting homomorphism, in Mathlib's sense, of the short exact sequence of the chains of `A`, of `B` and of the pair, whose long sequence is exact. -/
def relHomologyδ {A B : Set Z} (h : A ⊆ B) (n : ℕ) :
    E.relHomology φ B A h (n + 1) ⟶ (E.subsetChainComplex φ A).homology n :=
  (E.shortExact_pairShortComplex φ h).δ (n + 1) n rfl

/-- The map `H_n(B; E) → H_n(B, A; E)` of the long exact sequence of the pair `A ⊆ B`, induced
by the quotient map from the chains of `B` to the relative chains.

Convention: the second map of the source's long exact sequence, for any pair `A ⊆ B` of subspaces of a space `Z` over `Y` (the source: `B = Z = Y`, `A = Y'`): the map on homology of the quotient map of chains, a map of the long exact sequence of the short exact sequence of chains of the pair. -/
def relHomologyπ {A B : Set Z} (h : A ⊆ B) (n : ℕ) :
    (E.subsetChainComplex φ B).homology n ⟶ E.relHomology φ B A h n :=
  HomologicalComplex.homologyMap (cokernel.π _) n

/-- The relative singular homology `H_n(Y, Y'; E)` of the space `Y` and a subspace `Y'`, with
coefficients in the sheaf `E` on `Y`. -/
def relativeSingularHomology (Y' : Set Y) (n : ℕ) : ModuleCat.{u} K :=
  E.relHomology (𝟙 Y) Set.univ Y' (Set.subset_univ _) n

variable (E')

/-- The chain map from the singular chains of a subspace `A` of `Z` to those of a subspace `A'`
of `Z'` induced by a continuous map `G : Z → Z'` over `f` that takes `A` into `A'` and a
morphism `g` of sheaves over `f`. -/
def subsetMap (G : Z ⟶ Z') (g : E.HomOver E' f) (w : G ≫ φ' = φ ≫ f) (A : Set Z)
    (A' : Set Z') (hA : Set.MapsTo G A A') :
    E.subsetChainComplex φ A ⟶ E'.subsetChainComplex φ' A' :=
  mapChainMap E _ E' _ (TopCat.ofHom ⟨fun a => ⟨G a, hA a.2⟩,
    (G.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩) g
    (by ext a; exact congrArg (fun k : Z ⟶ Y' => k a.1) w)


private lemma subsetChainMap_comp_subsetMap (G : Z ⟶ Z') (g : E.HomOver E' f)
    (w : G ≫ φ' = φ ≫ f) {A B : Set Z} {A' B' : Set Z'} (h : A ⊆ B) (h' : A' ⊆ B')
    (hA : Set.MapsTo G A A') (hB : Set.MapsTo G B B') :
    E.subsetChainMap φ h ≫ E.subsetMap φ E' φ' G g w B B' hB =
      E.subsetMap φ E' φ' G g w A A' hA ≫ E'.subsetChainMap φ' h' := by
  unfold subsetChainMap subsetMap singularPushMap
  refine (mapChainMap_comp E _ E _ E' _ _ _ (HomOver.id E) g g _ _ ?_ fun _ _ => rfl).trans
    (Eq.trans ?_ (mapChainMap_comp E _ E' _ E' _ _ _ g (HomOver.id E') g _ _ ?_
      fun _ _ => rfl).symm)
  · ext a; exact congrArg (fun k : Z ⟶ Y' => k a.1) w
  · exact mapChainMap_congr E _ E' _ rfl g _ _
  · ext a; exact congrArg (fun k : Z ⟶ Y' => k a.1) w


/-- The chain map of complexes of relative chains induced by a map of pairs
`G : (B, A) → (B', A')` over `f` and a morphism `g` of sheaves over `f`: the map of cokernels
of the maps on the chains of the subspaces. -/
def relChainMap (G : Z ⟶ Z') (g : E.HomOver E' f) (w : G ≫ φ' = φ ≫ f) {A B : Set Z}
    {A' B' : Set Z'} (h : A ⊆ B) (h' : A' ⊆ B') (hA : Set.MapsTo G A A')
    (hB : Set.MapsTo G B B') : E.relChainComplex φ h ⟶ E'.relChainComplex φ' h' :=
  cokernel.map _ _ _ _ (E.subsetChainMap_comp_subsetMap φ E' φ' G g w h h' hA hB)

/-- The map `H_n(B, A; E) → H_n(B', A'; E')` of relative singular homology induced by a map of
pairs `G : (B, A) → (B', A')` over `f : Y → Y'` and a morphism `g` of sheaves over `f`: the map
on homology of the chain map of relative chains. -/
def relHomologyMap (G : Z ⟶ Z') (g : E.HomOver E' f) (w : G ≫ φ' = φ ≫ f) {A B : Set Z}
    {A' B' : Set Z'} (h : A ⊆ B) (h' : A' ⊆ B') (hA : Set.MapsTo G A A')
    (hB : Set.MapsTo G B B') (n : ℕ) :
    E.relHomology φ B A h n ⟶ E'.relHomology φ' B' A' h' n :=
  HomologicalComplex.homologyMap (E.relChainMap φ E' φ' G g w h h' hA hB) n

/-- The morphism of the short complexes of chains of two pairs induced by a map of pairs
`G : (B, A) → (B', A')` over `f` and a morphism `g` of sheaves over `f`: the induced chain maps
on the chains of `A`, on the chains of `B` and on the relative chains.

Convention: a part of the source's long exact sequence of a pair: that sequence is the one of the short exact sequence of chains `0 → C(A) → C(B) → C(B, A) → 0`, and this is the map between two such sequences induced by a map of pairs and of coefficients, which makes the long exact sequence natural. -/
def pairShortComplexMap (G : Z ⟶ Z') (g : E.HomOver E' f) (w : G ≫ φ' = φ ≫ f) {A B : Set Z}
    {A' B' : Set Z'} (h : A ⊆ B) (h' : A' ⊆ B') (hA : Set.MapsTo G A A')
    (hB : Set.MapsTo G B B') : E.pairShortComplex φ h ⟶ E'.pairShortComplex φ' h' where
  τ₁ := E.subsetMap φ E' φ' G g w A A' hA
  τ₂ := E.subsetMap φ E' φ' G g w B B' hB
  τ₃ := E.relChainMap φ E' φ' G g w h h' hA hB
  comm₁₂ := (E.subsetChainMap_comp_subsetMap φ E' φ' G g w h h' hA hB).symm
  comm₂₃ := by simp only [pairShortComplex, relChainMap, cokernel.π_desc]


private lemma relHomologyMap_comp_δ_π (G : Z ⟶ Z') (g : E.HomOver E' f)
    (w : G ≫ φ' = φ ≫ f) {A B C : Set Z} {A' B' C' : Set Z'} (hAB : A ⊆ B) (hBC : B ⊆ C)
    (hAB' : A' ⊆ B') (hBC' : B' ⊆ C') (hA : Set.MapsTo G A A') (hB : Set.MapsTo G B B')
    (hC : Set.MapsTo G C C') (n : ℕ) :
    E.relHomologyMap φ E' φ' G g w hBC hBC' hB hC (n + 1) ≫
        (E'.relHomologyδ φ' hBC' n ≫ E'.relHomologyπ φ' hAB' n) =
      (E.relHomologyδ φ hBC n ≫ E.relHomologyπ φ hAB n) ≫
        E.relHomologyMap φ E' φ' G g w hAB hAB' hA hB n := by
  have hδ : E.relHomologyδ φ hBC n ≫
      HomologicalComplex.homologyMap (E.subsetMap φ E' φ' G g w B B' hB) n =
      E.relHomologyMap φ E' φ' G g w hBC hBC' hB hC (n + 1) ≫ E'.relHomologyδ φ' hBC' n :=
    HomologicalComplex.HomologySequence.δ_naturality
      (E.pairShortComplexMap φ E' φ' G g w hBC hBC' hB hC)
      (E.shortExact_pairShortComplex φ hBC) (E'.shortExact_pairShortComplex φ' hBC') (n + 1) n
      rfl
  have hπ : HomologicalComplex.homologyMap (E.subsetMap φ E' φ' G g w B B' hB) n ≫
      E'.relHomologyπ φ' hAB' n =
      E.relHomologyπ φ hAB n ≫ E.relHomologyMap φ E' φ' G g w hAB hAB' hA hB n :=
    (HomologicalComplex.homologyMap_comp _ _ _).symm.trans
      ((congrArg (fun k => HomologicalComplex.homologyMap k n)
        (cokernel.π_desc _ _ _).symm).trans (HomologicalComplex.homologyMap_comp _ _ _))
  rw [← Category.assoc, ← hδ, Category.assoc, hπ, Category.assoc]


open Topology.FiniteRegularCWComplex

variable {E'}


private lemma skeletonLTSet_subset_succ (X : FiniteRegularCWComplex) (n : ℕ) :
    skeletonLTSet.{u} X n ⊆ skeletonLTSet X (n + 1) := fun _ hz =>
  (X.skeletonLT_eq (n + 1)).subset (RelCWComplex.skeletonLT_mono
    (by exact_mod_cast Nat.le_succ n) ((X.skeletonLT_eq n).symm.subset hz))


/-- The module of cellular `n`-chains of a complex `X` over `Y`: the relative singular homology
`H_n(X_n, X_{n-1}; E)` of its skeleta, with coefficients in `E` along the map to `Y`. -/
def cellularChainModule (P : CellOver Y) (n : ℕ) : ModuleCat.{u} K :=
  E.relHomology P.hom (skeletonLTSet P.left (n + 1)) (skeletonLTSet P.left n)
    (skeletonLTSet_subset_succ P.left n) n

/-- The cellular boundary map from the cellular `(n+1)`-chains to the cellular `n`-chains: the
connecting map `H_{n+1}(X_{n+1}, X_n; E) → H_n(X_n; E)` followed by the map
`H_n(X_n; E) → H_n(X_n, X_{n-1}; E)`. -/
def cellularD (P : CellOver Y) (n : ℕ) :
    E.cellularChainModule P (n + 1) ⟶ E.cellularChainModule P n :=
  E.relHomologyδ P.hom (skeletonLTSet_subset_succ P.left (n + 1)) n ≫
    E.relHomologyπ P.hom (skeletonLTSet_subset_succ P.left n) n

/-- The **cellular chain complex with local coefficients** `C^cell_*(X, E)` of a finite regular
cell complex `X` with a map `f : X → Y`, that is, of an object `P` of `Cell_Y`, with coefficients
in the sheaf `E` on `Y`. Write `X_i` for the union of the cells of `X` of dimension at most `i`,
so that `X_{-1}` is empty. In degree `n` the complex is the relative singular homology
`H_n(X_n, X_{n-1}; E)` of the pair of skeleta, with coefficients in `E` along `f`. The
differential `C^cell_{n+1} → C^cell_n` is the cellular boundary map: the connecting map
`H_{n+1}(X_{n+1}, X_n; E) → H_n(X_n; E)` of the pair `(X_{n+1}, X_n)` followed by the map
`H_n(X_n; E) → H_n(X_n, X_{n-1}; E)` of the pair `(X_n, X_{n-1})`.

See more: costello-tcft-calabi-yau p.47
See more: costello-tcft-calabi-yau p.47
Convention: this is the value at `X` of the functor `C^cell_*(-, E)` on `Cell_Y`, whose action on morphisms is `cellularChainFunctor`; the skeleta `X_i` are those recorded in the complex (`FiniteRegularCWComplex.skeletonLT`); coefficients: any sheaf of `K`-vector spaces on `Y`, a local system in the source. -/
def cellularChainComplex (P : CellOver Y) : ChainComplex (ModuleCat.{u} K) ℕ :=
  ChainComplex.of (E.cellularChainModule P) (E.cellularD P) fun n => by
    have h0 : E.relHomologyπ P.hom (skeletonLTSet_subset_succ P.left (n + 1)) (n + 1) ≫
        E.relHomologyδ P.hom (skeletonLTSet_subset_succ P.left (n + 1)) n = 0 :=
      (E.shortExact_pairShortComplex P.hom _).comp_δ (n + 1) n rfl
    exact (Category.assoc _ _ _).trans ((congrArg (fun x => _ ≫ x)
      ((Category.assoc _ _ _).symm.trans ((congrArg (fun x => x ≫ _) h0).trans
        zero_comp))).trans comp_zero)

variable (E')

/-- The chain map of cellular chain complexes induced by a continuous map `G` of the underlying
spaces of two complexes, lying over `f : Y → Y'` and taking each skeleton into the skeleton of
the same index, and a morphism `g` of sheaves over `f`: in each degree the induced map of
relative homology of the skeleta. -/
def cellularMapOver {P : CellOver Y} {Q : CellOver Y'} (G : toTop.obj P.left ⟶ toTop.obj Q.left)
    (g : E.HomOver E' f) (w : G ≫ Q.hom = P.hom ≫ f)
    (hG : ∀ k, Set.MapsTo G (skeletonLTSet P.left k) (skeletonLTSet Q.left k)) :
    E.cellularChainComplex P ⟶ E'.cellularChainComplex Q :=
  ChainComplex.ofHom
    (fun n => E.relHomologyMap P.hom E' Q.hom G g w _ _ (hG n) (hG (n + 1)) n) fun n => by
      rw [show (E'.cellularChainComplex Q).d (n + 1) n = E'.cellularD Q n from
          ChainComplex.of_d _ _ n,
        show (E.cellularChainComplex P).d (n + 1) n = E.cellularD P n from
          ChainComplex.of_d _ _ n]
      exact E.relHomologyMap_comp_δ_π P.hom E' Q.hom G g w
        (skeletonLTSet_subset_succ P.left n) (skeletonLTSet_subset_succ P.left (n + 1))
        (skeletonLTSet_subset_succ Q.left n) (skeletonLTSet_subset_succ Q.left (n + 1))
        (hG n) (hG (n + 1)) (hG (n + 2)) n


private lemma cellularMapOver_congr {P : CellOver Y} {Q : CellOver Y'}
    {G G' : toTop.obj P.left ⟶ toTop.obj Q.left} (h : G = G') (g : E.HomOver E' f)
    (w : G ≫ Q.hom = P.hom ≫ f)
    (hG : ∀ k, Set.MapsTo G (skeletonLTSet P.left k) (skeletonLTSet Q.left k)) :
    E.cellularMapOver E' G g w hG = E.cellularMapOver E' G' g (h ▸ w) (h ▸ hG) := by
  subst h; rfl

private lemma cellularMapOver_comp {Y'' : TopCat.{u}} (E'' : Y''.Sheaf (ModuleCat.{u} K))
    {f' : Y' ⟶ Y''} {P : CellOver Y} {Q : CellOver Y'} {R : CellOver Y''}
    (G : toTop.obj P.left ⟶ toTop.obj Q.left) (G' : toTop.obj Q.left ⟶ toTop.obj R.left)
    (g : E.HomOver E' f) (g' : E'.HomOver E'' f') (g'' : E.HomOver E'' (f ≫ f'))
    (w : G ≫ Q.hom = P.hom ≫ f) (w' : G' ≫ R.hom = Q.hom ≫ f')
    (hG : ∀ k, Set.MapsTo G (skeletonLTSet P.left k) (skeletonLTSet Q.left k))
    (hG' : ∀ k, Set.MapsTo G' (skeletonLTSet Q.left k) (skeletonLTSet R.left k))
    (hg : ∀ y x, g'.stalkMap (f y) (g.stalkMap y x) = g''.stalkMap y x) :
    E.cellularMapOver E' G g w hG ≫ E'.cellularMapOver E'' G' g' w' hG' =
      E.cellularMapOver E'' (G ≫ G') g''
        (by rw [Category.assoc, w', ← Category.assoc, w, Category.assoc])
        (fun k => (hG' k).comp (hG k)) := by
  have hw : (G ≫ G') ≫ R.hom = P.hom ≫ f ≫ f' := by
    rw [Category.assoc, w', ← Category.assoc, w, Category.assoc]
  ext n : 1
  simp only [cellularMapOver, HomologicalComplex.comp_f, relHomologyMap]
  refine (HomologicalComplex.homologyMap_comp _ _ _).symm.trans ?_
  congr 1
  refine coequalizer.hom_ext ?_
  change cokernel.π _ ≫ _ = cokernel.π _ ≫ _
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (cokernel.π_desc _ _ _)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (cokernel.π_desc _ _ _)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      ((mapChainMap_comp E _ E' _ E'' _ _ _ g g' g'' _ _
        (by ext a; exact congrArg (fun k : toTop.obj P.left ⟶ Y'' => k a.1) hw) hg).trans
        (mapChainMap_congr E _ E'' _ rfl g'' _ _))).trans
      (cokernel.π_desc _ _ _).symm)))))

private lemma cellularMapOver_comp_eq {Y'' : TopCat.{u}} (E'' : Y''.Sheaf (ModuleCat.{u} K))
    {f' : Y' ⟶ Y''} {f'' : Y ⟶ Y''} {P : CellOver Y} {Q : CellOver Y'} {R : CellOver Y''}
    (G : toTop.obj P.left ⟶ toTop.obj Q.left) (G' : toTop.obj Q.left ⟶ toTop.obj R.left)
    (G'' : toTop.obj P.left ⟶ toTop.obj R.left) (hf : f ≫ f' = f'') (hGG : G ≫ G' = G'')
    (g : E.HomOver E' f) (g' : E'.HomOver E'' f') (g'' : E.HomOver E'' f'')
    (w : G ≫ Q.hom = P.hom ≫ f) (w' : G' ≫ R.hom = Q.hom ≫ f')
    (w'' : G'' ≫ R.hom = P.hom ≫ f'')
    (hG : ∀ k, Set.MapsTo G (skeletonLTSet P.left k) (skeletonLTSet Q.left k))
    (hG' : ∀ k, Set.MapsTo G' (skeletonLTSet Q.left k) (skeletonLTSet R.left k))
    (hG'' : ∀ k, Set.MapsTo G'' (skeletonLTSet P.left k) (skeletonLTSet R.left k))
    (hg : ∀ y x, g'.stalkMap (f y) (g.stalkMap y x) =
      (hf.symm ▸ g'' : E.HomOver E'' (f ≫ f')).stalkMap y x) :
    E.cellularMapOver E' G g w hG ≫ E'.cellularMapOver E'' G' g' w' hG' =
      E.cellularMapOver E'' G'' g'' w'' hG'' := by
  subst hf hGG
  exact E.cellularMapOver_comp E' E'' G G' g g' g'' w w' hG hG' hg

private lemma cellularMapOver_id (P : CellOver Y) (w : 𝟙 _ ≫ P.hom = P.hom ≫ 𝟙 Y)
    (hG : ∀ k, Set.MapsTo (𝟙 (toTop.obj P.left)) (skeletonLTSet P.left k)
      (skeletonLTSet P.left k)) :
    E.cellularMapOver E (𝟙 _) (HomOver.id E) w hG = 𝟙 _ := by
  ext n : 1
  simp only [cellularMapOver, HomologicalComplex.id_f, relHomologyMap]
  refine Eq.trans ?_ (HomologicalComplex.homologyMap_id _ _)
  congr 1
  refine coequalizer.hom_ext ?_
  change cokernel.π _ ≫ _ = cokernel.π _ ≫ _
  exact (cokernel.π_desc _ _ _).trans ((congrArg (· ≫ cokernel.π
    (E.subsetChainMap P.hom (skeletonLTSet_subset_succ P.left n))) ((mapChainMap_congr E _ E _
      (G' := 𝟙 _) rfl (HomOver.id E) (by ext a; rfl) (by ext a; rfl)).trans
      (mapChainMap_id E _ (by ext a; rfl)))).trans
    ((Category.id_comp _).trans (Category.comp_id _).symm))

private lemma skeletonLTSet_mapsTo {X X' : FiniteRegularCWComplex} (α : X ⟶ X') (k : ℕ) :
    Set.MapsTo (toTop.{u}.map α) (skeletonLTSet X k) (skeletonLTSet X' k) := by
  intro z hz
  have : z.down ∈ α.1 ⁻¹' (((↑) : X'.carrier → Fin X'.ambientDim → ℝ) ⁻¹' X'.skeletonLT k) := by
    rw [α.2.2 k]; exact hz
  exact this


variable {E'}

/-- The functor of cellular chains with coefficients in `E`, from the category `Cell_Y` to chain
complexes of `K`-vector spaces: a complex `X` over `Y` goes to its cellular chain complex
`C^cell_*(X, E)`, and a morphism of `Cell_Y` to the chain map that it induces on the relative
homology of the skeleta. -/
def cellularChainFunctor : CellOver Y ⥤ ChainComplex (ModuleCat.{u} K) ℕ where
  obj P := E.cellularChainComplex P
  map α := E.cellularMapOver E (toTop.map α.left) (HomOver.id E)
    ((CostructuredArrow.w α).trans (Category.comp_id _).symm) (skeletonLTSet_mapsTo α.left)
  map_id P := E.cellularMapOver_id P _ _
  map_comp α β :=
    (E.cellularMapOver_congr E (G' := toTop.map α.left ≫ toTop.map β.left) rfl _ _ _).trans
      (E.cellularMapOver_comp E E _ _ (HomOver.id E) (HomOver.id E) (HomOver.id E) _ _ _ _
        fun _ _ => rfl).symm

/-- The chain complex `C_*(Y, E)` of a space `Y` with coefficients in the sheaf `E`: the direct
limit (colimit), over the category `Cell_Y` of finite regular cell complexes with a map to `Y`,
of the cellular chain complexes with coefficients in `E`,
`C_*(Y, E) = colim_{X ∈ Cell_Y} C^cell_*(X, E)`.

See more: costello-tcft-calabi-yau p.47
See more: costello-tcft-calabi-yau p.47
Convention: the coefficients are any sheaf of vector spaces over the field `K` on `Y`, where the source takes a local system. -/
def cellularColimitComplex : ChainComplex (ModuleCat.{u} K) ℕ :=
  colimit E.cellularChainFunctor

/-- The homology in degree `n` of the chain complex `C_*(Y, E)`. -/
def cellularColimitHomology (n : ℕ) : ModuleCat.{u} K :=
  E.cellularColimitComplex.homology n

variable {E}

/-- The natural transformation from the functor of cellular chains with coefficients in `E` to
the functor of cellular chains with coefficients in `E'` of the complex pushed forward along
`f : Y → Y'`, induced by a morphism `g` of sheaves over `f`. -/
def cellularChainNatTransOver (g : E.HomOver E' f) :
    E.cellularChainFunctor ⟶ CostructuredArrow.map f ⋙ E'.cellularChainFunctor where
  app P := E.cellularMapOver E' (Q := (CostructuredArrow.map f).obj P) (𝟙 _) g
    (Category.id_comp _) fun _ _ h => h
  naturality P Q α := by
    have w₁ : toTop.map α.left ≫ Q.hom = P.hom ≫ 𝟙 Y :=
      (CostructuredArrow.w α).trans (Category.comp_id _).symm
    have w₂ : toTop.map α.left ≫ (Q.hom ≫ f) = (P.hom ≫ f) ≫ 𝟙 Y' := by
      rw [Category.comp_id, ← Category.assoc, CostructuredArrow.w α]
    have w₃ : toTop.map α.left ≫ (Q.hom ≫ f) = P.hom ≫ f := by
      rw [← Category.assoc, CostructuredArrow.w α]
    exact (E.cellularMapOver_comp_eq E E' (P := P) (Q := Q)
      (R := (CostructuredArrow.map f).obj Q) (toTop.map α.left) (𝟙 _) (toTop.map α.left)
      (Category.id_comp f) (Category.comp_id _) (HomOver.id E) g g w₁ (Category.id_comp _) w₃
      (skeletonLTSet_mapsTo α.left) (fun _ _ h => h) (skeletonLTSet_mapsTo α.left)
      (fun _ _ => rfl)).trans
      (E.cellularMapOver_comp_eq E' E' (P := P) (Q := (CostructuredArrow.map f).obj P)
        (R := (CostructuredArrow.map f).obj Q) (𝟙 _) (toTop.map α.left) (toTop.map α.left)
        (Category.comp_id f) (Category.id_comp _) g (HomOver.id E') g (Category.id_comp _) w₂
        w₃ (fun _ _ h => h) (skeletonLTSet_mapsTo α.left) (skeletonLTSet_mapsTo α.left)
        (fun _ _ => rfl)).symm

/-- The chain map `C_*(Y, E) → C_*(Y', E')` induced by a continuous map `f : Y → Y'` and a
morphism `g` of sheaves over `f`: on the term of a complex `X` over `Y` it is the map of cellular
chains induced by `g`, into the term of the same complex taken over `Y'` through `f`. -/
def cellularColimitMapOver (g : E.HomOver E' f) :
    E.cellularColimitComplex ⟶ E'.cellularColimitComplex :=
  colimMap (cellularChainNatTransOver g) ≫
    colimit.pre E'.cellularChainFunctor (CostructuredArrow.map f)

end Sheaf

end TopCat

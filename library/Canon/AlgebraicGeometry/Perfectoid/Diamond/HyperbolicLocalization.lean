import Canon.AlgebraicGeometry.Perfectoid.Diamond.SolidKernel
import Canon.CategoryTheory.Triangulated.Subcategory
import Mathlib.CategoryTheory.Action
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
import Mathlib.CategoryTheory.Subfunctor.Image

universe w u v u₂ v₂

noncomputable section

open CategoryTheory Opposite Limits MonoidalCategory

namespace CategoryTheory.ActionCategory

/-- A map `φ : Y → Z`, equivariant along `ψ : M →* N`, acts on action categories:
`y ↦ φ y`, `(m : y → y') ↦ (ψ m : φ y → φ y')`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Definition IV.6.11.
Catalogue: nt-def-hyperbolic-localization-functor. -/
def mapMonoid {M N Y Z : Type v} [Monoid M] [Monoid N] [MulAction M Y] [MulAction N Z] (φ : Y → Z)
    (ψ : M →* N) (h : ∀ (m : M) (y : Y), φ (m • y) = ψ m • φ y) :
    ActionCategory M Y ⥤ ActionCategory N Z where
  obj y := objEquiv N Z (φ y.back)
  map {y _} u := ⟨ψ u.1, (h u.1 y.back).symm.trans (congrArg φ u.2)⟩
  map_id _ := Subtype.ext ψ.map_one
  map_comp u u' := Subtype.ext (ψ.map_mul u'.1 u.1)

end CategoryTheory.ActionCategory

namespace AlgebraicGeometry.Perfectoid.PerfdData

variable {C : Type u} [Category.{v} C] {P : PerfdData.{u, v, w} C} {X S : Cᵒᵖ ⥤ Type v}

variable (P) in
/-- `G ⊆ F` is cut out over `H ⊆ F` by `Q`-subsets: for `s ∈ H(T)`, `G ×_F T` is a `U ⊆ |T|` with
`Q U` (`g : T' → T` factors through `G` iff `|g|` lands in `U`). `Q` locally closed and stable under
generalization, `H = ⊤`: a locally closed sub-v-sheaf; `Q` clopen, `H = X^0`: open and closed in
`X^0`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Hypothesis IV.6.1.
Catalogue: nt-def-attractor-repeller-decomposition-for-a-gm-action. -/
def IsLocusWithin (Q : ∀ T : C, Set (P.space.obj T) → Prop) {F : Cᵒᵖ ⥤ Type v}
    (H G : Subfunctor F) : Prop :=
  ∀ (T : C) (s : F.obj (op T)), s ∈ H.obj (op T) → ∃ U : Set (P.space.obj T), Q T U ∧
    ∀ (T' : C) (g : T' ⟶ T), F.map g.op s ∈ G.obj (op T') ↔ Set.range (P.space.map g) ⊆ U

variable (P) in
/-- An action of `𝔾_m` (`Spa(R, R⁺) ↦ R^×`) on `X/S`: actions of `𝒪(T)^×` on `X(T)`, natural in
`T`, preserving the fibres of `f : X → S`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Hypothesis IV.6.1.
Catalogue: nt-def-attractor-repeller-decomposition-for-a-gm-action. -/
structure GmAction (f : X ⟶ S) where
  /-- The action of `𝒪(T)^×` on `X(T)`. -/
  act (T : Cᵒᵖ) : MulAction (P.ring.obj T)ˣ (X.obj T)
  map_smul {T T' : Cᵒᵖ} (g : T ⟶ T') (t : (P.ring.obj T)ˣ) (x : X.obj T) :
    letI := act; X.map g (t • x) = Units.map (P.ring.map g).hom.toMonoidHom t • X.map g x
  app_smul (T : Cᵒᵖ) (t : (P.ring.obj T)ˣ) (x : X.obj T) : letI := act; f.app T (t • x) = f.app T x

namespace GmAction

variable {f : X ⟶ S} (a : GmAction P f)

/-- The inverse action `t ⋆ x = t⁻¹ • x`: `(𝔸¹)⁻` is `𝔸¹` with the inverse action.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Hypothesis IV.6.1.
Catalogue: nt-def-attractor-repeller-decomposition-for-a-gm-action. -/
def inv : GmAction P f where
  act T := letI := a.act T; MulAction.compHom _ (invMonoidHom : (P.ring.obj T)ˣ →* _)
  map_smul g t x := by
    let := a.act
    have h := a.map_smul g t⁻¹ x
    rw [map_inv] at h
    exact h
  app_smul T t x := a.app_smul T t⁻¹ x

/-- The fixed points `X^0 = X^{𝔾_m} ⊆ X`: the `x ∈ X(T)` with `t • x|_{T'} = x|_{T'}` for every
`T' → T` and `t ∈ 𝒪(T')^×` (`h_T → X` is `𝔾_m`-invariant).
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Hypothesis IV.6.1.
Catalogue: nt-def-attractor-repeller-decomposition-for-a-gm-action. -/
def fixedLocus : Subfunctor X where
  obj T := {x | ∀ ⦃T' : Cᵒᵖ⦄ (g : T ⟶ T') (t : (P.ring.obj T')ˣ),
    letI := a.act T'; t • X.map g x = X.map g x}
  map g x hx T'' g' t := by
    have h := hx (g ≫ g') t
    rwa [Functor.map_comp_apply] at h

/-- `m : 𝔸¹ × U → U` is a `𝔾_m`-equivariant extension of the action on `U ⊆ X`: `m(t, x) = t • x`
for units, `m(tr, x) = t • m(r, x)`, natural in `T`, and the projection on the fixed points:
`m(r, x) = x` for `x ∈ X^0 ∩ U` (in the source a consequence of the separatedness of `X/S`, imposed
on decompositions through `IsProper`; kept as a law since the topology on `𝒪(T)` that would derive
it is not recorded). For `a.inv`: the repeller form `(𝔸¹)⁻ × U → U`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Hypothesis IV.6.1.
Catalogue: nt-def-attractor-repeller-decomposition-for-a-gm-action. -/
def IsAttractingExtension (U : Subfunctor X) (m : ∀ T : Cᵒᵖ, P.ring.obj T → U.obj T → U.obj T) :
    Prop :=
  letI := a.act
  (∀ T (t : (P.ring.obj T)ˣ) (x : U.obj T), (m T t x).1 = t • x.1) ∧
  (∀ T (t : (P.ring.obj T)ˣ) (r : P.ring.obj T) (x : U.obj T),
    (m T (t * r) x).1 = t • (m T r x).1) ∧
  (∀ ⦃T T' : Cᵒᵖ⦄ (g : T ⟶ T') (r : P.ring.obj T) (x : U.obj T),
    X.map g (m T r x).1 = (m T' (P.ring.map g r) ⟨X.map g x.1, U.map g x.2⟩).1) ∧
  ∀ T (r : P.ring.obj T) (x : U.obj T), x.1 ∈ a.fixedLocus.obj T → (m T r x).1 = x.1

/-- An action and its inverse have the same fixed points. -/
theorem _root_.ComplementaryLemmas.fixedLocus_inv : a.inv.fixedLocus = a.fixedLocus := by
  refine le_antisymm (fun T x hx T' g t => ?_) fun T x hx T' g t => hx g t⁻¹
  have h := hx g t⁻¹
  change (letI := a.act T'; t⁻¹⁻¹ • X.map g x = X.map g x) at h
  rwa [inv_inv] at h

/-- The limit map `U → X^0 ∩ U`, `x ↦ m(0, x)` (`lim_{t → 0} t • x`).
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Hypothesis IV.6.1.
Catalogue: nt-def-attractor-repeller-decomposition-for-a-gm-action. -/
def limitMap {U : Subfunctor X} {m : ∀ T : Cᵒᵖ, P.ring.obj T → U.obj T → U.obj T}
    (hm : a.IsAttractingExtension U m) : U.toFunctor ⟶ (a.fixedLocus ⊓ U).toFunctor where
  app T := TypeCat.ofHom fun x => ⟨(m T 0 x).1, fun T' g t => by
      let := a.act
      rw [hm.2.2.1 g 0 x, map_zero, ← hm.2.1 T' t 0, mul_zero], (m T 0 x).2⟩
  naturality T T' g := by
    ext x
    refine Subtype.ext ?_
    change (m T' 0 ⟨X.map g x.1, U.map g x.2⟩).1 = X.map g (m T 0 x).1
    rw [hm.2.2.1 g 0 x, map_zero]

end GmAction

variable (P) in
/-- The disjoint union `⊔ᵢ Gᵢ` of v-sheaves `Gᵢ ⊆ F` with maps `pᵢ : Gᵢ → Z` whose images are
disjoint (as `X^± = ⊔ᵢ X_i^±`, with `X_i^± → X^0`). A section of it over `T` is a pair
`(x, z) ∈ F(T) × Z(T)` that is v-locally of the form `(x, pᵢ(x))` with `x ∈ Gᵢ`; as the images are
disjoint, `z` tells `i`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Hypothesis IV.6.1.
Catalogue: nt-def-attractor-repeller-decomposition-for-a-gm-action. -/
def sigmaSubfunctor {F Z : Cᵒᵖ ⥤ Type v} {ι : Type} (G : ι → Subfunctor F)
    (p : ∀ i, (G i).toFunctor ⟶ Z) : Subfunctor (FunctorToTypes.prod F Z) :=
  (⨆ i, Subfunctor.range (FunctorToTypes.prod.lift (G i).ι (p i))).sheafify P.vTopology

variable (P) in
/-- `F = ⋃ᵢ Gᵢ` on points: for `s ∈ F(T)`, every point of `|T|` is the image of a point of some
`T' → T` with `s|_{T'} ∈ Gᵢ` for some `i`. This does not ask for a v-cover of `F` by the `Gᵢ`:
`ℙ¹ = 𝔸¹ ∪ {∞}` on points, but a quasicompact space with a map to `𝔸¹` has bounded image.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Hypothesis IV.6.1.
Catalogue: nt-def-attractor-repeller-decomposition-for-a-gm-action. -/
def _root_.ComplementaryLemmas.CoversPoints {F : Cᵒᵖ ⥤ Type v} {ι : Type} (G : ι → Subfunctor F) : Prop :=
  ∀ (T : C) (s : F.obj (op T)) (t : P.space.obj T), ∃ (i : ι) (T' : C) (g : T' ⟶ T),
    F.map g.op s ∈ (G i).obj (op T') ∧ t ∈ Set.range (P.space.map g)

/-- Hypothesis IV.6.1 for `𝔾_m` acting on `X/S`: locally closed `𝔾_m`-stable `X_i^+, X_i^- ⊆ X`
(`i < n`) with `𝔾_m`-equivariant extensions `(𝔸¹)^± × X_i^± → X_i^±`, `X^0 ∩ X_i^+ = X_i^0 =
X^0 ∩ X_i^-`, where `X^0` is the disjoint union of the open and closed `X_i^0`, and
`X = ⋃ᵢ X_i^+ = ⋃ᵢ X_i^-` on points. The standing hypotheses of §IV.6: `f` proper, and its base
changes `X ×_S T` to affinoid perfectoids `T` spatial (`dim.trg f < ∞` and the diamond condition are
not expressible).
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Hypothesis IV.6.1.
Catalogue: nt-def-attractor-repeller-decomposition-for-a-gm-action. -/
structure AttractorRepellerDecomposition {f : X ⟶ S} (a : GmAction P f) where
  /-- The number of pieces. -/
  n : ℕ
  /-- The attractors `X_i^+`. -/
  attr : Fin n → Subfunctor X
  /-- The repellers `X_i^-`. -/
  rep : Fin n → Subfunctor X
  /-- `(𝔸¹)⁺ × X_i^+ → X_i^+`. -/
  attrExt (i : Fin n) (T : Cᵒᵖ) : P.ring.obj T → (attr i).obj T → (attr i).obj T
  /-- `(𝔸¹)⁻ × X_i^- → X_i^-`. -/
  repExt (i : Fin n) (T : Cᵒᵖ) : P.ring.obj T → (rep i).obj T → (rep i).obj T
  isAttracting (i : Fin n) : a.IsAttractingExtension (attr i) (attrExt i)
  isRepelling (i : Fin n) : a.inv.IsAttractingExtension (rep i) (repExt i)
  isLocallyClosed_attr (i : Fin n) :
    P.IsLocusWithin (fun _ U => IsLocallyClosed U ∧ StableUnderGeneralization U) ⊤ (attr i)
  isLocallyClosed_rep (i : Fin n) :
    P.IsLocusWithin (fun _ U => IsLocallyClosed U ∧ StableUnderGeneralization U) ⊤ (rep i)
  fixedLocus_inf_attr (i : Fin n) : a.fixedLocus ⊓ attr i = a.fixedLocus ⊓ rep i
  isClopen (i : Fin n) : P.IsLocusWithin (fun _ => IsClopen) a.fixedLocus (a.fixedLocus ⊓ attr i)
  /-- The `X_i^0` are disjoint: `X_i^0 ∩ X_j^0` is the empty v-sheaf for `i ≠ j`. Over a `T` with
  `|T| = ∅`, where every v-sheaf has exactly one section, it lies in both. -/
  disjoint (i j : Fin n) : i ≠ j →
    a.fixedLocus ⊓ attr i ⊓ (a.fixedLocus ⊓ attr j) ≤ (⊥ : Subfunctor X).sheafify P.vTopology
  /-- `X^0 = ⋃ᵢ X_i^0`. As the `X_i^0` are open, they cover `X^0` v-locally. -/
  fixedLocus_le : a.fixedLocus ≤ (⨆ i, a.fixedLocus ⊓ attr i).sheafify P.vTopology
  coversPoints_attr : ComplementaryLemmas.CoversPoints P attr
  coversPoints_rep : ComplementaryLemmas.CoversPoints P rep
  isProper : P.IsProper f
  /-- `X ×_S T` is spatial for every affinoid perfectoid `T → S`; along a non-quasicompact `T`
  the base change is not quasicompact. -/
  isSpatial_pullback (T : C) : P.IsAffinoid T → ∀ s : yoneda.obj T ⟶ S, P.IsSpatial (pullback f s)

namespace AttractorRepellerDecomposition

variable {f : X ⟶ S} {a : GmAction P f} (d : AttractorRepellerDecomposition a)

/-- The v-sheaf `X⁺ = ⊔ᵢ X_i^+` with its maps to `X` and to `X^0`, a subsheaf of `X × X^0`:
`x ∈ X_i^+` corresponds to `(x, m⁺(0, x))`, and `m⁺(0, x) ∈ X_i^0` tells `i`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, IV.6.1. -/
def _root_.ComplementaryLemmas.attractor :
    Subfunctor (FunctorToTypes.prod X a.fixedLocus.toFunctor) :=
  P.sigmaSubfunctor d.attr fun i => a.limitMap (d.isAttracting i) ≫ Subfunctor.homOfLe inf_le_left

/-- The v-sheaf `X⁻ = ⊔ᵢ X_i^-` with its maps to `X` and to `X^0`, a subsheaf of `X × X^0`:
`x ∈ X_i^-` corresponds to `(x, m⁻(0, x))`, and `m⁻(0, x) ∈ X_i^0` tells `i`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, IV.6.1. -/
def _root_.ComplementaryLemmas.repeller : Subfunctor (FunctorToTypes.prod X a.fixedLocus.toFunctor) :=
  P.sigmaSubfunctor d.rep fun i => a.inv.limitMap (d.isRepelling i) ≫
    Subfunctor.homOfLe (inf_le_left.trans (ComplementaryLemmas.fixedLocus_inv a).le)

/-- `q⁺ : X⁺ = ⊔ᵢ X_i^+ → X`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Hypothesis IV.6.1.
Catalogue: nt-def-attractor-repeller-decomposition-for-a-gm-action. -/
def attractorMap : (ComplementaryLemmas.attractor d).toFunctor ⟶ X :=
  (ComplementaryLemmas.attractor d).ι ≫ FunctorToTypes.prod.fst

/-- `q⁻ : X⁻ = ⊔ᵢ X_i^- → X`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Hypothesis IV.6.1.
Catalogue: nt-def-attractor-repeller-decomposition-for-a-gm-action. -/
def repellerMap : (ComplementaryLemmas.repeller d).toFunctor ⟶ X :=
  (ComplementaryLemmas.repeller d).ι ≫ FunctorToTypes.prod.fst

/-- `p⁺ : X⁺ → X^0`, `x ↦ m⁺(0, x)` on `X_i^+` (the action extended to `{0} × X_i^+`).
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Hypothesis IV.6.1.
Catalogue: nt-def-attractor-repeller-decomposition-for-a-gm-action. -/
def attractorProj : (ComplementaryLemmas.attractor d).toFunctor ⟶ a.fixedLocus.toFunctor :=
  (ComplementaryLemmas.attractor d).ι ≫ FunctorToTypes.prod.snd

/-- `p⁻ : X⁻ → X^0`, `x ↦ m⁻(0, x)` on `X_i^-` (the action extended to `{0} × X_i^-`).
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Hypothesis IV.6.1.
Catalogue: nt-def-attractor-repeller-decomposition-for-a-gm-action. -/
def repellerProj : (ComplementaryLemmas.repeller d).toFunctor ⟶ a.fixedLocus.toFunctor :=
  (ComplementaryLemmas.repeller d).ι ≫ FunctorToTypes.prod.snd

/-- `i⁺ : X^0 → X⁺`, the inclusions `X_i^0 ⊆ X_i^+`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Hypothesis IV.6.1.
Catalogue: nt-def-attractor-repeller-decomposition-for-a-gm-action. -/
def fixedToAttractor : a.fixedLocus.toFunctor ⟶ (ComplementaryLemmas.attractor d).toFunctor :=
  Subfunctor.lift (FunctorToTypes.prod.lift a.fixedLocus.ι (𝟙 _)) <| by
    rintro T _ ⟨x, rfl⟩
    refine P.vTopology.superset_covering (fun T' g hg => ?_) (d.fixedLocus_le T x.2)
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ((Subfunctor.iSup_obj _ _).le hg)
    exact (Subfunctor.iSup_obj _ _).ge (Set.mem_iUnion.2 ⟨i, ⟨_, hi.2⟩, Prod.ext rfl
      (Subtype.ext ((d.isAttracting i).2.2.2 _ 0 ⟨_, hi.2⟩ hi.1))⟩)

/-- `i⁻ : X^0 → X⁻`, the inclusions `X_i^0 ⊆ X_i^-`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Hypothesis IV.6.1.
Catalogue: nt-def-attractor-repeller-decomposition-for-a-gm-action. -/
def fixedToRepeller : a.fixedLocus.toFunctor ⟶ (ComplementaryLemmas.repeller d).toFunctor :=
  Subfunctor.lift (FunctorToTypes.prod.lift a.fixedLocus.ι (𝟙 _)) <| by
    rintro T _ ⟨x, rfl⟩
    refine P.vTopology.superset_covering (fun T' g hg => ?_) (d.fixedLocus_le T x.2)
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ((Subfunctor.iSup_obj _ _).le hg)
    have hi' := (d.fixedLocus_inf_attr i).le _ hi
    exact (Subfunctor.iSup_obj _ _).ge (Set.mem_iUnion.2 ⟨i, ⟨_, hi'.2⟩, Prod.ext rfl
      (Subtype.ext ((d.isRepelling i).2.2.2 _ 0 ⟨_, hi'.2⟩
        ((ComplementaryLemmas.fixedLocus_inv a).ge _ hi'.1)))⟩)

variable {sm : CohomologicalSmoothness C} {D : (Cᵒᵖ ⥤ Cat.{v, v}) → Type u₂}
  [∀ X, Category.{v₂} (D X)] [∀ X, MonoidalCategory (D X)] {T : P.SheafTheory sm D}
  (K : CompactifiableKernels T)

/-- `L⁺_{X/S} = R(p⁺)_!(q⁺)^* : D(X, Λ) → D(X^0, Λ)` (Definition IV.6.4), for compactifiable `p⁺`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Definition IV.6.4.
Catalogue: nt-def-hyperbolic-localization-functor. -/
def hyperbolicLocalizationPlus
    (hp : K.IsCompactifiable (Functor.whiskerRight d.attractorProj typeToCat)) :
    D (X ⋙ typeToCat) ⥤ D (a.fixedLocus.toFunctor ⋙ typeToCat) :=
  T.pullback (Functor.whiskerRight d.attractorMap typeToCat) ⋙ K.lowerShriek _ hp

/-- `L⁻_{X/S} = R(p⁻)_* R(q⁻)^!` (Definition IV.6.4), `R(q⁻)^!` the right adjoint of `R(q⁻)_!`, for
compactifiable `q⁻`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Definition IV.6.4.
Catalogue: nt-def-hyperbolic-localization-functor. -/
def hyperbolicLocalizationMinus
    (hq : K.IsCompactifiable (Functor.whiskerRight d.repellerMap typeToCat))
    [(K.lowerShriek _ hq).IsLeftAdjoint] :
    D (X ⋙ typeToCat) ⥤ D (a.fixedLocus.toFunctor ⋙ typeToCat) :=
  (K.lowerShriek _ hq).rightAdjoint ⋙ T.pushforward (Functor.whiskerRight d.repellerProj typeToCat)

end AttractorRepellerDecomposition

section Monodromic

variable {P : PerfdData.{u, v, v} C} {f : X ⟶ S} (a : GmAction P f)

/-- The quotient prestack `X/𝔾_m`: over `T`, the action groupoid `X(T)//𝒪(T)^×`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Definition IV.6.11.
Catalogue: nt-def-hyperbolic-localization-functor. -/
def GmAction.quotientStack : Cᵒᵖ ⥤ Cat.{v, v} :=
  letI := a.act
  { obj T := Cat.of (ActionCategory (P.ring.obj T)ˣ (X.obj T))
    map g := (ActionCategory.mapMonoid (X.map g) (Units.map (P.ring.map g).hom.toMonoidHom)
      (a.map_smul g)).toCatHom
    map_id T := by
      have key : ∀ (φ : X.obj T → X.obj T) (ψ : (P.ring.obj T)ˣ →* (P.ring.obj T)ˣ) h,
          φ = id → ψ = MonoidHom.id _ → ActionCategory.mapMonoid φ ψ h = 𝟭 _ := by
        rintro _ _ _ rfl rfl; rfl
      exact Cat.Hom.ext (key _ _ (a.map_smul (𝟙 T)) (funext fun x => X.map_id_apply T x)
        (by
          ext
          simp only [CategoryTheory.Functor.map_id, CommRingCat.hom_id, RingHom.toMonoidHom_eq_coe,
            RingHom.coe_monoidHom_id, Units.map_id, MonoidHom.id_apply]))
    map_comp {T T' T''} g g' := by
      have key : ∀ (φ₁ : X.obj T → X.obj T') (φ₂ : X.obj T' → X.obj T'') (φ : X.obj T → X.obj T'')
          (ψ₁ : (P.ring.obj T)ˣ →* (P.ring.obj T')ˣ) (ψ₂ : (P.ring.obj T')ˣ →* (P.ring.obj T'')ˣ)
          (ψ : (P.ring.obj T)ˣ →* (P.ring.obj T'')ˣ) h₁ h₂ h,
          φ = φ₂ ∘ φ₁ → ψ = ψ₂.comp ψ₁ → ActionCategory.mapMonoid φ ψ h =
            ActionCategory.mapMonoid φ₁ ψ₁ h₁ ⋙ ActionCategory.mapMonoid φ₂ ψ₂ h₂ := by
        rintro _ _ _ _ _ _ _ _ _ rfl rfl; rfl
      exact Cat.Hom.ext (key _ _ _ _ _ _ (a.map_smul g) (a.map_smul g') (a.map_smul (g ≫ g'))
        (funext fun x => X.map_comp_apply g g' x) (by
          ext
          simp only [Functor.map_comp, CommRingCat.hom_comp, RingHom.toMonoidHom_eq_coe,
            Units.coe_map, MonoidHom.coe_coe, RingHom.coe_comp, Function.comp_apply,
            MonoidHom.coe_comp])) }

/-- The quotient map `X → X/𝔾_m`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Definition IV.6.11.
Catalogue: nt-def-hyperbolic-localization-functor. -/
def GmAction.quotientMap : X ⋙ typeToCat ⟶ a.quotientStack where
  app T := letI := a.act T; (Discrete.functor fun x => ActionCategory.objEquiv _ _ x).toCatHom
  naturality T T' g := Cat.Hom.ext (CategoryTheory.Functor.ext (fun _ => rfl) (by
    intro x y φ
    obtain rfl : x = y := Discrete.ext (Discrete.eq_of_hom φ)
    obtain rfl : φ = 𝟙 x := rfl
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
    exact ((eqToHom_trans _ _).trans (eqToHom_refl _ _)).symm))

variable {sm : CohomologicalSmoothness C} {D : (Cᵒᵖ ⥤ Cat.{v, v}) → Type u₂}
  [∀ X, Category.{v₂} (D X)] [∀ X, HasZeroObject (D X)] [∀ X, HasShift (D X) ℤ]
  [∀ X, Preadditive (D X)] [∀ X (n : ℤ), (shiftFunctor (D X) n).Additive]
  [∀ X, Pretriangulated (D X)] (T : P.SheafTheory sm D)

/-- The monodromic objects `D(X, Λ)^{𝔾_m-mon} ⊆ D(X, Λ)`: those that finite colimits and retracts
make out of objects pulled back along `X → X/𝔾_m`. The colimits are meant in stable ∞-categories,
where cones are finite colimits. As the pulled back objects are stable under shifts, this is the
smallest thick subcategory that contains them.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Definition IV.6.11.
Catalogue: nt-def-hyperbolic-localization-functor. -/
def GmAction.monodromic : ObjectProperty (D (X ⋙ typeToCat)) := fun A =>
  ∀ Q : ObjectProperty (D (X ⋙ typeToCat)), Q.IsThick →
    (T.pullback a.quotientMap).essImage ≤ Q → Q A

variable [∀ X, MonoidalCategory (D X)] (K : CompactifiableKernels T)

/-- The hyperbolic localization `L_{X/S} = L⁺_{X/S} : D(X, Λ)^{𝔾_m-mon} → D(X^0, Λ)`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Definition IV.6.11.
Catalogue: nt-def-hyperbolic-localization-functor. -/
def AttractorRepellerDecomposition.hyperbolicLocalization (d : AttractorRepellerDecomposition a)
    (hp : K.IsCompactifiable (Functor.whiskerRight d.attractorProj typeToCat)) :
    (a.monodromic T).FullSubcategory ⥤ D (a.fixedLocus.toFunctor ⋙ typeToCat) :=
  (a.monodromic T).ι ⋙ d.hyperbolicLocalizationPlus K hp

end Monodromic

variable (P) in
/-- The data of the proof of Theorem IV.6.5, for `f : Y → S` partially proper (through the maps
`Spa(R, R°) → Spa(R, R⁺)` of `L`): an automorphism `γ` of `Y` over `S` and a quasicompact open
`V ⊆ Y` with `Y = γ^ℤ · V`, whose unions of translates `V_n = ⋃_{m ≥ -n} γ^m(V)` are open.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §IV.6, unnumbered.
Catalogue: nt-con-the-auxiliary-functor-f-via-a-colimit-over-exhausting-transl. -/
structure TranslationDomain (L : P.PowerBoundedLocus) (f : X ⟶ S) where
  isPartiallyProper : L.IsPartiallyProper f
  /-- The translation `γ`. -/
  γ : Aut X
  hom_comp : γ.hom ≫ f = f
  /-- The open `V`. -/
  V : Subfunctor X
  isOpen : P.IsOpenSubfunctor V
  isQuasiCompact : P.IsQuasiCompact V.toFunctor
  isOpen_translates (n : ℕ) : P.IsOpenSubfunctor
    ((⨆ (m : ℤ) (_ : -(n : ℤ) ≤ m), V.preimage (γ ^ (-m)).hom).sheafify P.vTopology)
  /-- `Y = γ^ℤ · V`: the translates `γ^m(V) = (γ^{-m})⁻¹(V)`, `m ∈ ℤ`, cover `Y` v-locally. -/
  iSup_translates : (⨆ m : ℤ, V.preimage (γ ^ (-m)).hom).sheafify P.vTopology = ⊤

namespace TranslationDomain

variable {L : P.PowerBoundedLocus} {f : X ⟶ S} (V : TranslationDomain P L f)

/-- `n ↦ V_n = ⋃_{m ≥ -n} γ^m(V)` (the v-sheafified union; `γ^m(V)` the preimage under `γ^{-m}`).
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §IV.6, unnumbered.
Catalogue: nt-con-the-auxiliary-functor-f-via-a-colimit-over-exhausting-transl. -/
def exhaustion : ℕ ⥤ ObjectProperty.FullSubcategory (P.IsOpenSubfunctor (F := X)) where
  obj n := ⟨_, V.isOpen_translates n⟩
  map {n n'} h := ObjectProperty.homMk (homOfLE fun _ _ hs => by
    have hle : (⨆ (m : ℤ) (_ : -(n : ℤ) ≤ m), V.V.preimage (V.γ ^ (-m)).hom) ≤
        ⨆ (m : ℤ) (_ : -(n' : ℤ) ≤ m), V.V.preimage (V.γ ^ (-m)).hom :=
      iSup₂_mono' fun m hm => ⟨m, by have := leOfHom h; omega, le_rfl⟩
    exact P.vTopology.superset_covering (fun _ _ hg => hle _ hg) hs)

/-- `F : D(Y, Λ) → D(S, Λ)`, `A ↦ colim_n Rf_*(j_{n!}(A|_{V_n}))`. The colimit is the one in stable
∞-categories, along a lift `E` of the functors `A ↦ Rf_*(j_!(A|_U))` to these: in `D(S, Λ)` itself
it need not exist.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §IV.6, unnumbered.
Catalogue: nt-con-the-auxiliary-functor-f-via-a-colimit-over-exhausting-transl. -/
def auxiliaryFunctor.{w'} {sm : CohomologicalSmoothness C} {D : (Cᵒᵖ ⥤ Cat.{v, v}) → Type u₂}
    [∀ X, Category.{v₂} (D X)] {T : P.SheafTheory sm D} (E : ComplementaryLemmas.StableLift.{w'}
      (ComplementaryLemmas.pushforwardSupported T (Functor.whiskerRight f typeToCat))) :
    D (X ⋙ typeToCat) ⥤ D (S ⋙ typeToCat) :=
  E.colimit V.exhaustion

end TranslationDomain

end AlgebraicGeometry.Perfectoid.PerfdData

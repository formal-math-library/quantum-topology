import Canon.AlgebraicTopology.Spectrum.LEC
import Canon.AlgebraicTopology.Spectrum.SmashProduct
import Mathlib.Topology.Algebra.Module.FiniteDimension

universe u u' v w w'

open CategoryTheory OnePoint Topology
noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {U' : Type u'} [NormedAddCommGroup U'] [InnerProductSpace ℝ U']

namespace IndexingSet

/-- The image `fV ⊆ U'` of a finite-dimensional `V ⊆ U` under a linear isometry `f : U → U'`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §10.1, unnumbered.
Catalogue: ht-con-change-of-universe-pull-back-functor. -/
abbrev mapIsometry (f : U →ₗᵢ[ℝ] U') (V : (univ : IndexingSet U)) : (univ : IndexingSet U') :=
  ⟨V.1.map f.toLinearMap, by
    have : FiniteDimensional ℝ V.1 := V.2
    exact (inferInstance : FiniteDimensional ℝ (V.1.map f.toLinearMap))⟩

/-- The preimage `f⁻¹W ⊆ U`, the largest subspace of `U` that `f` maps into `W ⊆ U'`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §10.1, unnumbered.
Catalogue: ht-con-change-of-universe-push-forward-functor. -/
abbrev comapIsometry (f : U →ₗᵢ[ℝ] U') (W : (univ : IndexingSet U')) : (univ : IndexingSet U) :=
  ⟨W.1.comap f.toLinearMap, by
    have : FiniteDimensional ℝ W.1 := W.2
    exact FiniteDimensional.of_injective (f.toLinearMap.restrict fun x hx => hx)
      fun a b h => Subtype.ext (f.injective (congrArg Subtype.val h))⟩

end IndexingSet
open IndexingSet (mapIsometry comapIsometry)

/-- The homeomorphism `S^{W-V} ≅ S^{fW-fV}`, `a ↦ f a`, induced by a linear isometry `f`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §10.1, unnumbered.
Catalogue: ht-con-change-of-universe-pull-back-functor. -/
def sphereHomeomorph (f : U →ₗᵢ[ℝ] U') (V W : (IndexingSet.univ : IndexingSet U)) :
    OnePoint ↥(W.1 ⊓ V.1ᗮ) ≃ₜ OnePoint ↥((mapIsometry f W).1 ⊓ (mapIsometry f V).1ᗮ) :=
  have : FiniteDimensional ℝ W.1 := W.2
  Homeomorph.onePointCongr <| LinearEquiv.toContinuousLinearEquiv
    ((Submodule.equivMapOfInjective f.toLinearMap f.injective _).trans (LinearEquiv.ofEq _ _ (by
      ext y
      simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.mem_orthogonal,
        LinearIsometry.coe_toLinearMap]
      constructor
      · rintro ⟨x, ⟨hxW, hxV⟩, rfl⟩
        exact ⟨⟨x, hxW, rfl⟩, by
          rintro _ ⟨v, hv, rfl⟩; exact (f.inner_map_map v x).trans (hxV v hv)⟩
      · rintro ⟨⟨x, hxW, rfl⟩, h⟩
        exact ⟨x, ⟨hxW, fun v hv =>
          (f.inner_map_map v x).symm.trans (h _ ⟨v, hv, rfl⟩)⟩, rfl⟩)))
    |>.toHomeomorph

/-- The *pull-back* `f*Y` of a prespectrum `Y` over `U'` along a linear isometry `f : U → U'`:
`(f*Y)_V = Y_{fV}`, `i_{V,W}(y, a) = i_{fV,fW}(y, f a)` under `S^{W-V} ≅ S^{fW-fV}`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §10.1, unnumbered.
Catalogue: ht-con-change-of-universe-pull-back-functor. -/
def Prespectrum.pullback (f : U →ₗᵢ[ℝ] U') (Y : Prespectrum.{u', v} (IndexingSet.univ (U := U'))) :
    Prespectrum.{u, v} (IndexingSet.univ (U := U)) where
  space V := Y.space (mapIsometry f V)
  base V := Y.base _
  structureMap V W h := (Y.structureMap _ _ (Submodule.map_mono h)).comp
    ((ContinuousMap.id _).prodMap ⟨sphereHomeomorph f V W, (sphereHomeomorph f V W).continuous⟩)
  structureMap_base V W h a := Y.structureMap_base _ _ _ _
  structureMap_infty V W h x := Y.structureMap_infty _ _ _ x
  structureMap_self V x := by
    change Y.structureMap _ _ _ (x, OnePoint.some ⟨f (0 : ↥(V.1 ⊓ V.1ᗮ)).1, _⟩) = x
    simp only [ZeroMemClass.coe_zero, map_zero]
    exact Y.structureMap_self _ x
  structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ x a b := by
    change Y.structureMap _ _ _ (Y.structureMap _ _ _ (x, OnePoint.some ⟨f a.1, _⟩),
      OnePoint.some ⟨f b.1, _⟩) = Y.structureMap _ _ _ (x, OnePoint.some ⟨f (a.1 + b.1), _⟩)
    rw [Y.structureMap_trans]; simp only [map_add]

/-- The *pull-back functor* `f* : S_{U'} → S_U` (`î^{f*Y}` is `î^Y` then `S^{W-V} ≅ S^{fW-fV}`).
See more: Rezk, Notes on the Hopkins–Miller theorem, §10.1, unnumbered.
Catalogue: ht-con-change-of-universe-pull-back-functor. -/
def Spectrum.pullback (f : U →ₗᵢ[ℝ] U') :
    Spectrum.{u', v} (IndexingSet.univ (U := U')) ⥤
      Spectrum.{u, v} (IndexingSet.univ (U := U)) where
  obj Y := ⟨Y.obj.pullback f, fun V W h => by
    let e := (Homeomorph.arrowCongr (sphereHomeomorph f V W).symm
      (Homeomorph.refl (Y.obj.space (mapIsometry f W)))).subtype
      (p := fun g => g ∞ = Y.obj.base _) (q := fun g => g ∞ = Y.obj.base _) fun _ => Iff.rfl
    have key : (Y.obj.pullback f).adjointStructureMap V W h = e ∘ Y.obj.adjointStructureMap _ _
        (Submodule.map_mono h) := by funext y; apply Subtype.ext; ext a; rfl
    rw [key]; exact e.isHomeomorph.comp (Y.property _ _ (Submodule.map_mono h))⟩
  map g := ObjectProperty.homMk ⟨fun V => g.hom.map (mapIsometry f V), fun V => g.hom.map_base _,
    fun V W h p => g.hom.map_structureMap _ _ _ _⟩

/-- A map `(f_*X)^pre → Y`, `(f_*X)^pre_W = X_V ∧ S^{W-fV}`, `V = f⁻¹W`: based `g_W` with
`g_{W'}(i(x, c), p) = i_{W,W'}(g_W(x, a), b)` whenever `a + b = p + f c` in `W' - fV`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §10.1, unnumbered.
Catalogue: ht-con-change-of-universe-push-forward-functor. -/
@[ext]
structure PushforwardHom (f : U →ₗᵢ[ℝ] U') (X : Prespectrum.{u, v} (IndexingSet.univ (U := U)))
    (Y : Prespectrum.{u', w} (IndexingSet.univ (U := U'))) where
  /-- The map `g_W : X_{f⁻¹W} × S^{W-f(f⁻¹W)} → Y_W`. -/
  map : ∀ W, C(X.space (comapIsometry f W) × OnePoint
    ↥(W.1 ⊓ ((comapIsometry f W).1.map f.toLinearMap)ᗮ), Y.space W)
  /-- `g_W(*, a) = *`. -/
  map_base : ∀ W a, map W (X.base _, a) = Y.base W
  /-- `g_W(x, ∞) = *`. -/
  map_infty : ∀ W x, map W (x, ∞) = Y.base W
  /-- Compatibility with the structure maps. -/
  map_structureMap : ∀ (W W' : IndexingSet.univ (U := U')) (h : W.1 ≤ W'.1) x
    (a : ↥(W.1 ⊓ ((comapIsometry f W).1.map f.toLinearMap)ᗮ)) (b : ↥(W'.1 ⊓ W.1ᗮ))
    (p : ↥(W'.1 ⊓ ((comapIsometry f W').1.map f.toLinearMap)ᗮ))
    (c : ↥((comapIsometry f W').1 ⊓ (comapIsometry f W).1ᗮ)), (a : U') + b = p + f c →
    map W' (X.structureMap _ _ (Submodule.comap_mono h) (x, OnePoint.some c), OnePoint.some p) =
      Y.structureMap W W' h (map W (x, OnePoint.some a), OnePoint.some b)

/-- The *push-forward* `f_*X = ℓ((f_*X)^pre)`: a spectrum `E` over `U'` with `η : (f_*X)^pre → E`
through which every map `(f_*X)^pre → Y` to a spectrum factors as `φ ∘ η` for a unique `φ`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §10.1, unnumbered.
Catalogue: ht-con-change-of-universe-push-forward-functor. -/
structure Pushforward (f : U →ₗᵢ[ℝ] U') (X : Spectrum.{u, v} (IndexingSet.univ (U := U))) where
  /-- The spectrum `f_*X`. -/
  spectrum : Spectrum.{u', w} (IndexingSet.univ (U := U'))
  /-- The unit `η : (f_*X)^pre → f_*X`. -/
  unit : PushforwardHom f X.obj spectrum.obj
  /-- Every `g : (f_*X)^pre → Y` factors uniquely through `η`. -/
  universal : ∀ (Y : Spectrum.{u', w} (IndexingSet.univ (U := U')))
    (g : PushforwardHom f X.obj Y.obj),
    ∃! φ : spectrum ⟶ Y, ∀ W, (φ.hom.map W).comp (unit.map W) = g.map W

/-- The space `map_L(T, T') ⊆ map(T, T')` of maps over `L` between spaces `p : T → L`,
`p' : T' → L`: the maps `g` with `p' ∘ g = p`, with the compact-open subspace topology.
See more: Rezk, Notes on the Hopkins–Miller theorem, §10.3, unnumbered.
Catalogue: ht-not-space-of-l-maps-between-spaces-over-l. -/
abbrev _root_.ContinuousMap.OverMap {L T T' : Type*} [TopologicalSpace L] [TopologicalSpace T]
    [TopologicalSpace T'] (p : C(T, L)) (p' : C(T', L)) : Type _ :=
  {g : C(T, T') // p'.comp g = p}

variable {T : Type*} [TopologicalSpace T] (ξ : C(T, LinearIsometrySpace U U'))
/-- A map `T ⋉ X → Y` over a continuous `ξ : T → L(U, U')`: maps of prespectra
`h_t : X → ξ(t)*Y` such that for compact `K ⊆ T` with `ξ(t)V ⊆ W` (`t ∈ K`),
`(t, w, x) ↦ i_{ξ(t)V,W}(h_t x, w)` is continuous on the Thom space `K^{W-ξ(V)} ∧ X_V`, the
one-point compactification of `{(t, w) : w ⊥ ξ(t)V}`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §10.3, unnumbered.
See more: Rezk, Notes on the Hopkins–Miller theorem, §10.3, unnumbered (after Proposition 10.5).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition A.5.1.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §16, definition of ⋉
before Proposition 19; Proposition 20; Mandell–May, Equivariant orthogonal spectra and S-modules;
Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 5.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §16, definition of ⋉
before Proposition 19; Proposition 20; Mandell–May, Equivariant orthogonal spectra and S-modules;
Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §2.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §16, definition of ⋉
before Proposition 19; Proposition 20; Mandell–May, Equivariant orthogonal spectra and S-modules;
Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory.
Catalogue: ht-def-twisted-half-smash-product. -/
structure TwistedHom (X : Prespectrum.{u, v} (IndexingSet.univ (U := U)))
    (Y : Prespectrum.{u', v} (IndexingSet.univ (U := U'))) where
  /-- The map `h_t : X → ξ(t)*Y`. -/
  hom : ∀ t, X ⟶ Y.pullback (ξ t).toLinearIsometry
  /-- Continuity on the Thom space over each compact `K ⊆ T`. -/
  continuous_thom : ∀ (K : Set T), IsCompact K →
    ∀ V W (hK : ∀ t ∈ K, (mapIsometry (ξ t).toLinearIsometry V).1 ≤ W.1),
    Continuous fun q : OnePoint
      {p : T × W.1 //
        p.1 ∈ K ∧ (p.2 : U') ∈ (mapIsometry (ξ p.1).toLinearIsometry V).1ᗮ} × X.space V =>
    q.1.elim (Y.base W) fun p => Y.structureMap _ W (hK _ p.2.1)
      ((hom p.1.1).map V q.2, OnePoint.some ⟨p.1.2, p.1.2.2, p.2.2⟩)

/-- The *twisted half-smash product* `T ⋉ X`, `ξ : T → L(U, U')` a map: a spectrum `E` over `U'`
with `η : T ⋉ X → E` through which every `T ⋉ X → Y` factors as `φ ∘ η_t = h_t` for a unique `φ`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §10.3, unnumbered.
See more: Rezk, Notes on the Hopkins–Miller theorem, §10.3, unnumbered (after Proposition 10.5).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition A.5.1.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §16, definition of ⋉
before Proposition 19; Proposition 20; Mandell–May, Equivariant orthogonal spectra and S-modules;
Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 5.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §16, definition of ⋉
before Proposition 19; Proposition 20; Mandell–May, Equivariant orthogonal spectra and S-modules;
Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §2.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §16, definition of ⋉
before Proposition 19; Proposition 20; Mandell–May, Equivariant orthogonal spectra and S-modules;
Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory.
Catalogue: ht-def-twisted-half-smash-product. -/
structure TwistedHalfSmash (X : Spectrum.{u, v} (IndexingSet.univ (U := U))) where
  /-- The spectrum `T ⋉ X`. -/
  spectrum : Spectrum.{u', v} (IndexingSet.univ (U := U'))
  /-- The unit `η : T ⋉ X → E`. -/
  unit : TwistedHom ξ X.obj spectrum.obj
  /-- Every map `T ⋉ X → Y` factors uniquely through `η`. -/
  universal : ∀ (Y : Spectrum.{u', v} (IndexingSet.univ (U := U')))
    (g : TwistedHom ξ X.obj Y.obj),
    ∃! φ : spectrum ⟶ Y, ∀ t V, (φ.hom.map _).comp ((unit.hom t).map V) = (g.hom t).map V

variable {L : Type w'} [TopologicalSpace L] (ι : C(L, LinearIsometrySpace U U'))
  (X : Spectrum.{u, v} (IndexingSet.univ (U := U)))
  (Y : Spectrum.{u', v} (IndexingSet.univ (U := U')))
/-- The set `S(X, Y) = ⊔_{l ∈ L} S_U(X, ι(l)*Y)` over a space `L` with a map
`ι : L → L(U, U')` (the source: `L = L(U, U')`, `ι = id`), projection `(l, h) ↦ l`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §10.3, unnumbered (after Proposition 10.5).
Catalogue: ht-con-parametrized-mapping-space-s-x-y-over-the-linear-isometries. -/
def ParamMapSpace : Type (max u v w') :=
  Σ l : L, X.obj ⟶ Y.obj.pullback (ι l).toLinearIsometry

/-- Elmendorf's topology on `S(X, Y)`: the finest making continuous every `h : T → S(X, Y)`, `T`
compact Hausdorff, with `π ∘ h : T → L` continuous and `t ↦ h(t)` a `TwistedHom` (`T ⋉ X` is not
constructed). Compact is the source's first case (p. 22), and its other `T` are colimits of their
compacta (p. 23). The source's `T` lie in its `Top`, compactly generated weak Hausdorff (p. 16); For `ι ≠ id` the topology is not claimed to be the pulled-back
one.
See more: Rezk, Notes on the Hopkins–Miller theorem, §10.3, unnumbered (after Proposition 10.5).
Catalogue: ht-con-parametrized-mapping-space-s-x-y-over-the-linear-isometries. -/
instance : TopologicalSpace (ParamMapSpace ι X Y) :=
  ⨆ (T : Type (max u v w')) (_ : TopologicalSpace T) (_ : CompactSpace T) (_ : T2Space T)
    (h : T → ParamMapSpace ι X Y)
    (hc : Continuous fun t => (h t).1)
    (_ : ∃ g : TwistedHom (ι.comp ⟨fun t => (h t).1, hc⟩) X.obj Y.obj, ∀ t, g.hom t = (h t).2),
    TopologicalSpace.coinduced h ‹_›

end CoordinateFree

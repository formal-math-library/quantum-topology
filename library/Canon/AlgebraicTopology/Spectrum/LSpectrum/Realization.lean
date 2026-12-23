import Canon.AlgebraicTopology.Spectrum.LSpectrum.Basic
import Canon.AlgebraicTopology.SimplicialObject.TwoSidedBar
import Mathlib.AlgebraicTopology.SingularSet
/-!
# Smash products, realizations and totalizations of spectra

The smash product of spectra over a linear isometry, the monad of the linear isometries of one
variable and its algebras, the `𝕃`-spectra, and for spectra the tensors and cotensors with spaces,
the realization of simplicial spectra and the totalization of cosimplicial ones.
-/

universe u v

open CategoryTheory Limits Opposite
noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

set_option hygiene false in
local notation "ℒ(" n ")" => LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U

set_option hygiene false in
local notation "𝕌" => (IndexingSet.univ : IndexingSet U)

open IndexingSet (mapIsometry)

/-- A map `f ⋉ (E₁ ∧ ⋯ ∧ E_j) → Y`, `f ∈ ℒ(j)`: based multimaps `g_V : E₁(V₁) ∧ ⋯ ∧ E_j(V_j) → Y_W`,
`W = f(V₁ ⊕ ⋯ ⊕ V_j)`, with `g(i(x₁, a₁), …, i(x_j, a_j)) = i(g(x), f(a₁, …, a_j))` (the universal
properties of the external smash product on `Uʲ` and of `f_*`); for `j = 0` a point of `Y_0`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §I.3.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §2, after
Notations 2.4; May, Operadic tensor products and smash products; Schwede, Global homotopy theory,
arXiv:1802.09382, Definition 3.5.1.
See more: Rezk, Notes on the Hopkins–Miller theorem, §10.2, unnumbered.
Catalogue: ht-con-external-smash-product-of-spectra-via-a-linear-isometry-of-u. -/
structure InternalSmashHom {j : ℕ} (f : ℒ(j)) (E : Fin j → Prespectrum.{u, v} 𝕌)
    (Y : Prespectrum.{u, v} 𝕌) where
  /-- The multimap `g_V : ∏ E_i(V_i) → Y_W`, `W = f(⊕V)`. -/
  map : ∀ (V : Fin j → 𝕌) (W : 𝕌), W.1 = (IndexingSet.imageLevel f V).1 →
    C(∀ i, (E i).space (V i), Y.space W)
  /-- `g_V` is based in each variable. -/
  map_base : ∀ V W h (x : ∀ i, (E i).space (V i)) i, x i = (E i).base (V i) →
    map V W h x = Y.base W
  /-- `g(i(x₁, a₁), …, i(x_j, a_j)) = i(g(x), f(a₁, …, a_j))`. -/
  map_structureMap : ∀ (V V' : Fin j → 𝕌) (hV : ∀ i, (V i).1 ≤ (V' i).1) (W W' : 𝕌) h h'
    (hW : W.1 ≤ W'.1) (x : ∀ i, (E i).space (V i)) (a : ∀ i, ↥((V' i).1 ⊓ (V i).1ᗮ))
    (b : ↥(W'.1 ⊓ W.1ᗮ)), (b : U) = f (WithLp.toLp 2 fun i => (a i : U)) →
    map V' W' h' (fun i => (E i).structureMap _ _ (hV i) (x i, OnePoint.some (a i))) =
      Y.structureMap W W' hW (map V W h x, OnePoint.some b)

/-- The *internal smash product* `f ⋉ (E₁ ∧ ⋯ ∧ E_j)` of spectra `E_i` on `U` determined by
`f ∈ ℒ(j) = J(Uʲ, U)`: the push-forward along `f` of the external smash product on `Uʲ`, a spectrum
`E` on `U` with `η : f ⋉ (E₁ ∧ ⋯ ∧ E_j) → E` through which every such map factors uniquely.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §I.3.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §2, after
Notations 2.4; May, Operadic tensor products and smash products.
See more: Rezk, Notes on the Hopkins–Miller theorem, §10.2, unnumbered.
Catalogue: ht-con-external-smash-product-of-spectra-via-a-linear-isometry-of-u. -/
structure InternalSmash {j : ℕ} (f : ℒ(j)) (E : Fin j → Spectrum.{u, v} 𝕌) where
  /-- The spectrum `f ⋉ (E₁ ∧ ⋯ ∧ E_j)`. -/
  spectrum : Spectrum.{u, v} 𝕌
  /-- The unit `η : f ⋉ (E₁ ∧ ⋯ ∧ E_j) → E`. -/
  unit : InternalSmashHom f (fun i => (E i).obj) spectrum.obj
  /-- Every map `f ⋉ (E₁ ∧ ⋯ ∧ E_j) → Y` factors uniquely through `η`. -/
  universal : ∀ (Y : Spectrum.{u, v} 𝕌) (g : InternalSmashHom f (fun i => (E i).obj) Y.obj),
    ∃! φ : spectrum ⟶ Y, ∀ V W h x, φ.hom.map W (unit.map V W h x) = g.map V W h x

variable (U) in
/-- The monad `𝕃` on `S_U`, `𝕃X = ℒ(1) ⋉ X` (`ℒ(1) = J(U, U)`, `ξ = id`), given by its universal
map `ι_g : X → g*𝕃X`: `𝕃f` acts by `f`, the unit is `η = ι_id`, and the product `μ : 𝕃𝕃X → 𝕃X`,
induced by composition `ℒ(1) × ℒ(1) → ℒ(1)`, sends `ι_g(ι_h x)` to `ι_{g∘h}(x)`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §3, before
Definition 3.1 (μ, η); after Theorem 3.2 (𝕃E); Ando, Blumberg, Gepner, Hopkins, Rezk, Units of ring
spectra and Thom spectra, arXiv:0810.4535, 5.2.
Catalogue: ht-def-the-monad-l-on-the-category-of-spectra. -/
structure LinearIsometriesMonad where
  /-- The monad `𝕃`. -/
  toMonad : Monad (Spectrum.{u, v} 𝕌)
  /-- The universal map `ι : ℒ(1) ⋉ X → 𝕃X`. -/
  ι : ∀ X, TwistedHom (ContinuousMap.id (LinearIsometrySpace U U)) X.obj (toMonad.obj X).obj
  /-- Every map `ℒ(1) ⋉ X → Y` factors uniquely through `ι`. -/
  universal : ∀ X (Y : Spectrum.{u, v} 𝕌)
    (g : TwistedHom (ContinuousMap.id (LinearIsometrySpace U U)) X.obj Y.obj),
    ∃! φ : toMonad.obj X ⟶ Y, ∀ t V, (φ.hom.map _).comp (((ι X).hom t).map V) = (g.hom t).map V
  /-- `𝕃f(ι_g x) = ι_g(f x)`. -/
  map_ι : ∀ {X Y : Spectrum.{u, v} 𝕌} (f : X ⟶ Y) (g : LinearIsometrySpace U U) V x,
    (toMonad.map f).hom.map (mapIsometry g.toLinearIsometry V) (((ι X).hom g).map V x) =
      ((ι Y).hom g).map V (f.hom.map V x)
  /-- `η(x) = ι_id(x)`. -/
  η_eq : ∀ X V x, (toMonad.η.app X).hom.map V x ≍ ((ι X).hom ⟨LinearIsometry.id⟩).map V x
  /-- `μ(ι_g(ι_h x)) = ι_{g∘h}(x)`. -/
  μ_eq : ∀ X (g h : LinearIsometrySpace U U) V x,
    (toMonad.μ.app X).hom.map (mapIsometry g.toLinearIsometry (mapIsometry h.toLinearIsometry V))
        (((ι (toMonad.obj X)).hom g).map (mapIsometry h.toLinearIsometry V)
          (((ι X).hom h).map V x)) ≍
      ((ι X).hom ⟨g.toLinearIsometry.comp h.toLinearIsometry⟩).map V x

/-- An *`𝕃`-spectrum*: an `𝕃`-algebra `(M, ξ : 𝕃M → M)`, `ξ ∘ η_M = id`, `ξ ∘ 𝕃ξ = ξ ∘ μ_M`. A map
of `𝕃`-spectra is a map of spectra `f` with `f ∘ ξ_M = ξ_N ∘ 𝕃f`; they form `S_U[𝕃]` (Mathlib's
`Monad.Algebra` and its category).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition I.4.2.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
3.1; Blumberg, Cohen, Schlichtkrull, Topological Hochschild homology of Thom spectra and the free
loop space, arXiv:0811.0553; Perrone, Notes on Category Theory, arXiv:1912.10642, Definition 5.2.5.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 6.2 (p. 19).
Catalogue: ht-def-l-spectrum. -/
abbrev LSpectrum (𝕃 : LinearIsometriesMonad.{u, v} U) : Type _ := 𝕃.toMonad.Algebra

variable {A : IndexingSet U}

variable (A) in
/-- The tensoring `(K, X) ↦ K ⊗ X = K₊ ∧ X` of spectra on `A` over spaces: a bifunctor with
`η : K × X_V → (K ⊗ X)_V` exhibiting `K ⊗ X` as the `Tensor` of `K` and `X`, `K ⊗ f` and `g ⊗ X`
acting by `f` and `g`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition X.1.1.
See more: Rezk, Notes on the Hopkins–Miller theorem, §8.3 (K ⊗ X); §13 (realization).
See more: Rezk, Notes on the Hopkins–Miller theorem, §13, unnumbered (p. 29).
Catalogue: ht-def-geometric-realization-of-a-simplicial-object. -/
structure SpectrumTensoring where
  /-- `(K, X) ↦ K ⊗ X`. -/
  functor : TopCat.{v} ⥤ Spectrum.{u, v} A ⥤ Spectrum.{u, v} A
  /-- `η : (K ⊗ X)_pre → K ⊗ X`. -/
  unit : ∀ (K : TopCat.{v}) (X : Spectrum.{u, v} A), TensorHom K X.obj ((functor.obj K).obj X).obj
  /-- Every `g : (K ⊗ X)_pre → Y` factors uniquely through `η`. -/
  universal : ∀ (K : TopCat.{v}) (X Y : Spectrum.{u, v} A) (g : TensorHom K X.obj Y.obj),
    ∃! φ : (functor.obj K).obj X ⟶ Y, ∀ V, (φ.hom.map V).comp ((unit K X).map V) = g.map V
  /-- `(K ⊗ f)(η(k, x)) = η(k, f x)`. -/
  map_unit_right : ∀ (K : TopCat.{v}) {X Y : Spectrum.{u, v} A} (f : X ⟶ Y) V (k : K) x,
    ((functor.obj K).map f).hom.map V ((unit K X).map V (k, x)) =
      (unit K Y).map V (k, f.hom.map V x)
  /-- `(g ⊗ X)(η(k, x)) = η(g k, x)`. -/
  map_unit_left : ∀ {K K' : TopCat.{v}} (g : K ⟶ K') (X : Spectrum.{u, v} A) V (k : K) x,
    ((functor.map g).app X).hom.map V ((unit K X).map V (k, x)) = (unit K' X).map V (g.hom k, x)

/-- The *geometric realization* `|K_•| = ∫^q K_q ∧ Δ^q₊` of a simplicial spectrum `K_•`:
`SimplicialObject.realization` for `(L, X) ↦ |L| ⊗ X` (`SSet.toTop`, `T` a tensoring), so that
`|Δ[q]| ⊗ K_q = K_q ∧ Δ^q₊`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition X.1.1.
See more: Rezk, Notes on the Hopkins–Miller theorem, §8.3 (K ⊗ X); §13 (realization).
See more: Rezk, Notes on the Hopkins–Miller theorem, §13, unnumbered (p. 29).
Catalogue: ht-def-geometric-realization-of-a-simplicial-object. -/
def Spectrum.geometricRealization (T : SpectrumTensoring.{u, v} A)
    (K : SimplicialObject (Spectrum.{u, v} A))
    [HasCoend (functorTensorProductDiagram (SSet.toTop ⋙ T.functor)
      (unopUnop SimplexCategory ⋙ SSet.stdSimplex) K)] : Spectrum.{u, v} A :=
  SimplicialObject.realization (SSet.toTop ⋙ T.functor) K

/-- The function spectrum `F(K₊, X) = X^K` of a spectrum `X` by a locally compact space `K`: the
prespectrum `Prespectrum.cotensor` (levels `map(K, X_V)`), a spectrum because `î_{V,W}` of `X^K` is
`map(K, î_{V,W})` followed by the exchange `map(K, Ω^{W-V} X_W) ≅ Ω^{W-V} map(K, X_W)` (exponential
law; `K` and `S^{W-V}` locally compact).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §X.3.
See more: Malkiewich, Spectra and stable homotopy theory.
Catalogue: ht-def-totalization-tot. -/
def Spectrum.cotensor (X : Spectrum.{u, v} A) (K : Type v) [TopologicalSpace K]
    [LocallyCompactSpace K] : Spectrum.{u, v} A := ⟨X.obj.cotensor K, by
  intro V W h
  have : FiniteDimensional ℝ W.1 := A.finiteDimensional_of_mem _ W.2
  have : FiniteDimensional ℝ ↥(W.1 ⊓ V.1ᗮ) := Submodule.finiteDimensional_of_le inf_le_left
  have e := X.property V W h
  let Φ : C(K, C(OnePoint ↥(W.1 ⊓ V.1ᗮ), X.obj.space W)) ≃ₜ
      C(OnePoint ↥(W.1 ⊓ V.1ᗮ), C(K, X.obj.space W)) :=
    Homeomorph.curry.symm.trans
      (((Homeomorph.prodComm _ _).arrowCongr (Homeomorph.refl _)).trans Homeomorph.curry)
  let g : C(X.obj.space V, C(OnePoint ↥(W.1 ⊓ V.1ᗮ), X.obj.space W)) :=
    ⟨fun x => (X.obj.adjointStructureMap V W h x).1, continuous_subtype_val.comp e.continuous⟩
  have hg : Topology.IsEmbedding g := Topology.IsEmbedding.subtypeVal.comp e.isEmbedding
  rw [isHomeomorph_iff_isEmbedding_surjective]
  refine ⟨(Topology.IsEmbedding.subtypeVal.of_comp_iff).1 ?_, fun ψ => ?_⟩
  · exact Φ.isEmbedding.comp (ContinuousMap.isEmbedding_postcomp g hg)
  · let ζ := Φ.symm ψ.1
    have hζ : ∀ k, ζ k OnePoint.infty = X.obj.base W := fun k =>
      congrArg (fun f : C(K, X.obj.space W) => f k) ψ.2
    let z : C(K, X.obj.space V) := ⟨fun k => e.homeomorph.symm ⟨ζ k, hζ k⟩,
      e.homeomorph.symm.continuous.comp (ζ.continuous.subtype_mk _)⟩
    refine ⟨z, Subtype.ext (ContinuousMap.ext fun a => ContinuousMap.ext fun k => ?_)⟩
    exact congrArg (fun f : ContinuousMap.BasedMap _ _ => f.1 a)
      (e.homeomorph.apply_symm_apply ⟨ζ k, hζ k⟩)⟩

variable (A) in
/-- The cotensoring `(K, X) ↦ F(K₊, X) = X^K` of spectra on `A` by locally compact spaces:
`F(K₊, X)_V = map(K, X_V)` (compact-open topology, basepoint the constant map, structure maps
pointwise; `Prespectrum.cotensor`), `F(K, f) = f ∘ −` and `F(g, X) = − ∘ g`. Restricted to locally
compact `K`: for general `K` the exponential law fails in the compact-open topology and `X^K`
need not be a spectrum (EKMM work in compactly generated spaces).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §X.3.
See more: Malkiewich, Spectra and stable homotopy theory.
Catalogue: ht-def-totalization-tot. -/
def Spectrum.cotensorFunctor :
    (ObjectProperty.FullSubcategory fun K : TopCat.{v} => LocallyCompactSpace K)ᵒᵖ ⥤
      Spectrum.{u, v} A ⥤ Spectrum.{u, v} A where
  obj K :=
    have := K.unop.property
    { obj X := X.cotensor K.unop.obj
      map f := ObjectProperty.homMk
        ⟨fun V => ⟨fun z => (f.hom.map V).comp z, ContinuousMap.continuous_postcomp _⟩,
          fun V => ContinuousMap.ext fun _ => f.hom.map_base V,
          fun V W h p => ContinuousMap.ext fun _ => f.hom.map_structureMap V W h (_, p.2)⟩
      map_id _ := rfl
      map_comp _ _ := rfl }
  map g :=
    { app X := ObjectProperty.homMk
        ⟨fun V => ⟨fun z => z.comp g.unop.hom.hom, ContinuousMap.continuous_precomp _⟩,
          fun _ => rfl, fun _ _ _ _ => rfl⟩ }
  map_id _ := rfl
  map_comp _ _ := rfl

set_option hygiene false in
/-- The topological simplices `q ↦ |Δ^q|` (`SimplexCategory.toTop`), compact, as locally compact
spaces. -/
local notation "Δtop" => ObjectProperty.lift (fun K : TopCat.{v} => LocallyCompactSpace K)
  SimplexCategory.toTop.{v}
  fun n => inferInstanceAs (LocallyCompactSpace (ULift (stdSimplex ℝ (Fin (n.len + 1)))))

variable (A) in
/-- The *totalization* `Tot K^• = ∫_q F(Δ^q₊, K^q)` of a cosimplicial spectrum `K^•`: the functor
cotensor product over `Δ` of `K^•` against the topological simplices `|Δ^q|`
(`SimplexCategory.toTop`) for the cotensoring `F(K₊, X) = X^K` (`Spectrum.cotensorFunctor`).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §X.3.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 19.6; Loregian, This is the (co)end, my only (co)friend, arXiv:1501.02503v4, Definition
7.33; Rezk, Notes on the Hopkins–Miller theorem.
Catalogue: ht-def-totalization-tot. -/
def Spectrum.totalization (K : CosimplicialObject (Spectrum.{u, v} A))
    [HasEnd (functorCotensorProductDiagram (Spectrum.cotensorFunctor A) Δtop K)] :
    Spectrum.{u, v} A :=
  functorCotensorProduct (Spectrum.cotensorFunctor A) Δtop K

end CoordinateFree

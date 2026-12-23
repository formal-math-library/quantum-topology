import Canon.AlgebraicTopology.Spectrum.Equivariant.GeometricFixedPoints.Universe
import Canon.Lemmas.ComplementaryLemmas.GeometricProducts.FixedPoints
import Canon.Lemmas.ComplementaryLemmas.ShiftedSpectrum.Bimorphism
import Canon.Lemmas.ComplementaryLemmas.SpectrumHocolim.Pairing

/-!
# Products of homotopy colimits of fixed points

For orthogonal `G`-spectra `X`, `Y`, `Z`, a bimorphism from `X` and `Y` to `Z` and representations
`V`, `W` there are products `X(ℝⁿ ⊕ V) × Y(ℝᵐ ⊕ W) → Z(ℝⁿ⁺ᵐ ⊕ V ⊕ W)`. On fixed points, and for a
diagram of representations with direct sums, they give products of homotopy colimits.

## Main definitions

* `ComplementaryLemmas.GeometricProducts.shiftedProduct`: the products of the spectra `X(- ⊕ V)`.
* `ComplementaryLemmas.GeometricProducts.DirectSums`: direct sums in a diagram of representations.
* `ComplementaryLemmas.GeometricProducts.hocolimProduct`: the products of the homotopy colimits of the
  spectra `F (X(- ⊕ Vᵢ))`, for a functor `F` with products.
-/

namespace ComplementaryLemmas.GeometricProducts

universe u v w

open CategoryTheory OrthogonalSpectrum Module
open scoped RealInnerProductSpace

noncomputable section

section Isometries

variable {V W V' W' U U' : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
  [NormedAddCommGroup U'] [InnerProductSpace ℝ U']

/-- Two isometric embeddings with orthogonal images as one of the direct sum. -/
def joinIsometry (φ : V →ₗᵢ[ℝ] U) (ψ : W →ₗᵢ[ℝ] U) (h : ∀ v w, ⟪φ v, ψ w⟫ = 0) :
    WithLp 2 (V × W) →ₗᵢ[ℝ] U :=
  LinearMap.isometryOfInner
    { toFun x := φ x.fst + ψ x.snd
      map_add' x y := by
        rw [WithLp.add_fst, WithLp.add_snd, map_add, map_add, add_add_add_comm]
      map_smul' r x := by
        rw [WithLp.smul_fst, WithLp.smul_snd, map_smul, map_smul, smul_add, RingHom.id_apply] }
    fun x y => by
      change ⟪φ x.fst + ψ x.snd, φ y.fst + ψ y.snd⟫ = _
      rw [inner_add_left, inner_add_right, inner_add_right, h,
        real_inner_comm (φ y.fst) (ψ x.snd), h, add_zero, zero_add, φ.inner_map_map,
        ψ.inner_map_map, WithLp.prod_inner_apply]
      rfl

theorem comp_joinIsometry {φ : V →ₗᵢ[ℝ] U} {ψ : W →ₗᵢ[ℝ] U} (h : ∀ v w, ⟪φ v, ψ w⟫ = 0)
    {φ' : V' →ₗᵢ[ℝ] U'} {ψ' : W' →ₗᵢ[ℝ] U'} (h' : ∀ v w, ⟪φ' v, ψ' w⟫ = 0) {α : V →ₗᵢ[ℝ] V'}
    {β : W →ₗᵢ[ℝ] W'} {γ : U →ₗᵢ[ℝ] U'} (h₁ : γ.comp φ = φ'.comp α) (h₂ : γ.comp ψ = ψ'.comp β) :
    γ.comp (joinIsometry φ ψ h) = (joinIsometry φ' ψ' h').comp (isometrySum α β) :=
  LinearIsometry.ext fun x => (map_add γ _ _).trans (congrArg₂ (· + ·)
    (congrArg (fun σ : V →ₗᵢ[ℝ] U' => σ x.fst) h₁) (congrArg (fun σ : W →ₗᵢ[ℝ] U' => σ x.snd) h₂))

end Isometries

section Naturality

variable {V V' W W' U U' : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup U'] [InnerProductSpace ℝ U'] [FiniteDimensional ℝ U']
  {X X' Y Y' Z Z' : OrthogonalSpectrum.{u}} {n m k : ℕ} (h : n + m = k)

/-- The products `X(ℝⁿ ⊕ V) × Y(ℝᵐ ⊕ W) → Z(ℝᵏ ⊕ U)` of an embedding `s` of `V ⊕ W` in `U` are
natural in the inner product spaces. -/
theorem embeddedProduct_map (b : Bimorphism X Y Z) {φ : V →ₗᵢ[ℝ] V'} {ψ : W →ₗᵢ[ℝ] W'}
    {χ : U →ₗᵢ[ℝ] U'} {s : WithLp 2 (V × W) →ₗᵢ[ℝ] U} {s' : WithLp 2 (V' × W') →ₗᵢ[ℝ] U'}
    (hs : χ.comp s = s'.comp (isometrySum φ ψ)) (x : (shiftedSpectrum V X).X n)
    (y : (shiftedSpectrum W Y).X m) :
    (shiftedMap Z χ).f k ((shiftedMap Z s).f k ((shiftedBimorphism V W b).map n m k h x y)) =
      (shiftedMap Z s').f k ((shiftedBimorphism V' W' b).map n m k h ((shiftedMap X φ).f n x)
        ((shiftedMap Y ψ).f m y)) := by
  have e : shiftedMap Z s ≫ shiftedMap Z χ =
      shiftedMap Z (isometrySum φ ψ) ≫ shiftedMap Z s' := by
    rw [← shiftedMap_comp, hs, shiftedMap_comp]
  exact (congrArg (fun α => MatrixGroupSpectrum.Hom.f α k
    ((shiftedBimorphism V W b).map n m k h x y)) e).trans
      (congrArg ((shiftedMap Z s').f k) (shiftedBimorphism_map b h φ ψ x y).symm)

/-- The products `X(ℝⁿ ⊕ V) × Y(ℝᵐ ⊕ W) → Z(ℝᵏ ⊕ U)` are natural in the spectra. -/
theorem embeddedProduct_hom {b : Bimorphism X Y Z} {b' : Bimorphism X' Y' Z'} {f : X ⟶ X'}
    {g : Y ⟶ Y'} {e : Z ⟶ Z'}
    (he : ∀ n m k i x y, e.f k (b.map n m k i x y) = b'.map n m k i (f.f n x) (g.f m y))
    (s : WithLp 2 (V × W) →ₗᵢ[ℝ] U) (x : (shiftedSpectrum V X).X n)
    (y : (shiftedSpectrum W Y).X m) :
    (shiftedHom U e).f k ((shiftedMap Z s).f k ((shiftedBimorphism V W b).map n m k h x y)) =
      (shiftedMap Z' s).f k ((shiftedBimorphism V W b').map n m k h ((shiftedHom V f).f n x)
        ((shiftedHom W g).f m y)) :=
  (congrArg (fun α => MatrixGroupSpectrum.Hom.f α k ((shiftedBimorphism V W b).map n m k h x y))
    (shiftedHom_shiftedMap e s)).trans
      (congrArg ((shiftedMap Z' s).f k) (shiftedBimorphism_hom b b' f g e he h x y))

end Naturality

variable {G : Type v} [Group G] {K : Type w} [CommGroup K] (ι : G →* K)

/-- An isometric embedding of a direct sum of representations that commutes with the actions. -/
structure SumEmbedding (V W U : Action EuclideanSpaceCat.{u} K) where
  /-- The embedding. -/
  toIsometry : WithLp 2 (V.V × W.V) →ₗᵢ[ℝ] U.V
  comm (k : K) : LinearIsometry.comp (U.ρ k) toIsometry =
    toIsometry.comp (isometrySum (V.ρ k) (W.ρ k))

/-- The groups `G` and `K` act on the products `X(ℝⁿ ⊕ V) × Y(ℝᵐ ⊕ W) → Z(ℝᵏ ⊕ U)` through both
factors. -/
theorem embeddedProduct_ρ {V W U : Action EuclideanSpaceCat.{u} K} (s : SumEmbedding V W U)
    {X Y Z : GSpectrum.{u} G} (b : GBimorphism X Y Z) (g : G) (a : K) {n m k : ℕ} (h : n + m = k)
    (x : (shiftedSpectrum V.V X.V).X n) (y : (shiftedSpectrum W.V Y.V).X m) :
    (shiftedHom U.V (Z.ρ g) ≫ shiftedMap Z.V (U.ρ a)).f k ((shiftedMap Z.V s.toIsometry).f k
      ((shiftedBimorphism V.V W.V b.toBimorphism).map n m k h x y)) =
    (shiftedMap Z.V s.toIsometry).f k ((shiftedBimorphism V.V W.V b.toBimorphism).map n m k h
      ((shiftedHom V.V (X.ρ g) ≫ shiftedMap X.V (V.ρ a)).f n x)
      ((shiftedHom W.V (Y.ρ g) ≫ shiftedMap Y.V (W.ρ a)).f m y)) :=
  (congrArg ((shiftedMap Z.V (U.ρ a)).f k)
    (embeddedProduct_hom h (fun _ _ _ => b.map_ρ g) s.toIsometry x y)).trans
      (embeddedProduct_map h b.toBimorphism (s.comm a) _ _)

/-- The orthogonal `G`-spectrum `X(- ⊕ V)`, on which `G` acts through `X` and, by `ι`, through the
representation `V` of `K`. -/
abbrev shiftedBy (V : Action EuclideanSpaceCat.{u} K) (X : GSpectrum.{u} G) : GSpectrum.{u} G :=
  ((diagonalAction ι).obj (((actionBifunctor spectrumShift).obj V).obj X)).V

/-- The products `X(ℝⁿ ⊕ V) × Y(ℝᵐ ⊕ W) → Z(ℝᵏ ⊕ U)`, for spectra with an action of `G` and
representations of `K`, of an embedding of `V ⊕ W` in `U`. -/
def shiftedProduct {V W U : Action EuclideanSpaceCat.{u} K} (s : SumEmbedding V W U)
    {X Y Z : GSpectrum.{u} G} (b : GBimorphism X Y Z) :
    GBimorphism (shiftedBy ι V X) (shiftedBy ι W Y) (shiftedBy ι U Z) where
  toBimorphism := (shiftedBimorphism V.V W.V b.toBimorphism).postcomp (shiftedMap Z.V s.toIsometry)
  map_ρ g _ _ _ h x y := embeddedProduct_ρ s b g (ι g) h x y

/-- The map `X(- ⊕ V) → X(- ⊕ W)` of a map of representations. -/
def shiftedByMap {V W : Action EuclideanSpaceCat.{u} K} (φ : V ⟶ W) (X : GSpectrum.{u} G) :
    shiftedBy ι V X ⟶ shiftedBy ι W X :=
  ((diagonalAction ι).map (((actionBifunctor spectrumShift).map φ).app X)).hom

section Hocolim

variable {J : Type u} [SmallCategory J]

/-- Direct sums in a diagram of representations: a sum `i + j` of the indices with maps from `i` and
`j` that give orthogonal subrepresentations. -/
structure DirectSums (V : J ⥤ Action EuclideanSpaceCat.{u} K) where
  /-- The sum of two indices. -/
  add : J × J ⥤ J
  /-- The map from the first summand. -/
  inl : CategoryTheory.Prod.fst J J ⟶ add
  /-- The map from the second summand. -/
  inr : CategoryTheory.Prod.snd J J ⟶ add
  inner_eq_zero (i j : J) (v : (V.obj i).V) (w : (V.obj j).V) :
    ⟪(V.map (inl.app (i, j))).hom v, (V.map (inr.app (i, j))).hom w⟫ = 0

variable {V : J ⥤ Action EuclideanSpaceCat.{u} K} (S : DirectSums V)

/-- The embedding `Vᵢ ⊕ Vⱼ → V_{i+j}`. -/
def DirectSums.embedding (i j : J) :
    SumEmbedding (V.obj i) (V.obj j) (V.obj (S.add.obj (i, j))) where
  toIsometry := joinIsometry (V.map (S.inl.app (i, j))).hom (V.map (S.inr.app (i, j))).hom
    (S.inner_eq_zero i j)
  comm k := comp_joinIsometry _ _ ((V.map (S.inl.app (i, j))).comm k).symm
    ((V.map (S.inr.app (i, j))).comm k).symm

theorem DirectSums.embedding_naturality {i i' j j' : J} (f : i ⟶ i') (g : j ⟶ j') :
    LinearIsometry.comp (V.map (S.add.map (X := (i, j)) (Y := (i', j')) (f, g))).hom
      (S.embedding i j).toIsometry =
    (S.embedding i' j').toIsometry.comp (isometrySum (V.map f).hom (V.map g).hom) := by
  have e {a b c d : J} {p : a ⟶ b} {q : b ⟶ d} {r : a ⟶ c} {t : c ⟶ d} (h : p ≫ q = r ≫ t) :
      (V.map r).hom ≫ (V.map t).hom = (V.map p).hom ≫ (V.map q).hom := by
    rw [← Action.comp_hom, ← Action.comp_hom, ← V.map_comp, ← V.map_comp, h]
  exact comp_joinIsometry (S.inner_eq_zero i j) (S.inner_eq_zero i' j')
    (e (S.inl.naturality (X := (i, j)) (Y := (i', j')) (f, g)))
    (e (S.inr.naturality (X := (i, j)) (Y := (i', j')) (f, g)))

variable {F : GSpectrum.{u} G ⥤ OrthogonalSpectrum.{u}} (μ : ProductFunctor F)
  {X Y Z : GSpectrum.{u} G} (b : GBimorphism X Y Z) {n m k : ℕ} (h : n + m = k)

/-- The products of the terms. -/
def levelPairing :
    spectrumHocolim.LevelPairing S.add ((V ⋙ shiftedValue ι F).flip.obj X ⋙ Action.forget _ K)
      ((V ⋙ shiftedValue ι F).flip.obj Y ⋙ Action.forget _ K)
      ((V ⋙ shiftedValue ι F).flip.obj Z ⋙ Action.forget _ K) n m k where
  toFun i j := (μ.mul (shiftedProduct ι (S.embedding i j) b)).map n m k h
  naturality {i i' j j'} f g x y :=
    (μ.natural (b := shiftedProduct ι (S.embedding i j) b)
      (b' := shiftedProduct ι (S.embedding i' j') b) (f := shiftedByMap ι (V.map f) X)
      (g := shiftedByMap ι (V.map g) Y)
      (e := shiftedByMap ι (V.map (S.add.map (X := (i, j)) (Y := (i', j')) (f, g))) Z)
      (fun _ _ _ h x y => embeddedProduct_map h b.toBimorphism (S.embedding_naturality f g) x y)
      h x y).symm
  base_left i j y := ((μ.mul (shiftedProduct ι (S.embedding i j) b)).map_base n m k h
    ((F.obj (shiftedBy ι (V.obj i) X)).base n) y).1
  base_right i j x := ((μ.mul (shiftedProduct ι (S.embedding i j) b)).map_base n m k h x
    ((F.obj (shiftedBy ι (V.obj j) Y)).base m)).2

/-- The products of the points of the homotopy colimits of the spectra `F (X(- ⊕ Vᵢ))`. -/
def hocolimProduct : ((hocolimShift ι F V).obj X).V.X n → ((hocolimShift ι F V).obj Y).V.X m →
    ((hocolimShift ι F V).obj Z).V.X k :=
  spectrumHocolim.pairing (levelPairing ι S μ b h)

end Hocolim

end

end ComplementaryLemmas.GeometricProducts

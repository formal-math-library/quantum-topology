import Canon.AlgebraicTopology.Spectrum.ContinuousFunctor
import Canon.AlgebraicTopology.Spectrum.Symmetric.SimplicialEnrichment
import Canon.AlgebraicTopology.Spectrum.Symmetric.SuspensionSpectrum

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite

namespace PointedSSet

/-- A triple on a simplicial functor: an S∗-functor `T` on pointed simplicial sets (its functor
`T.toFunctor` with the simplicial enrichment `Map(X, Y) → Map(TX, TY)`) together with natural
transformations `η : Id → T` and `μ : T T → T` satisfying the triple (monad) laws. Not asked: that
`η` and `μ` are simplicial (`PointedSimplicialNatTrans`), i.e. commute with the enrichment; this is
our choice, since the source does not make this requirement explicit. This is the simplicial case
of the triples of the source; the continuous case is `PointedTop.ContinuousTriple`.
See more: Schwede, Symmetric spectra, p. 149, unnumbered.
Catalogue: ht-con-multiplication-on-the-spectrum-of-a-functor-carrying-a-tripl. -/
structure SimplicialTriple extends PointedSSet.PointedSimplicialFunctor.{u} where
  /-- The unit `η : Id → T`. -/
  η : 𝟭 PointedSSet.{u} ⟶ toFunctor
  /-- The multiplication `μ : T T → T`. -/
  μ : toFunctor ⋙ toFunctor ⟶ toFunctor
  /-- Associativity: `μ ∘ T(μ) = μ ∘ μ_T`. -/
  assoc : ∀ X, toFunctor.map (μ.app X) ≫ μ.app X = μ.app (toFunctor.obj X) ≫ μ.app X
  /-- Left unit: `μ ∘ η_T = 1`. -/
  left_unit : ∀ X, η.app (toFunctor.obj X) ≫ μ.app X = 𝟙 _
  /-- Right unit: `μ ∘ T(η) = 1`. -/
  right_unit : ∀ X, toFunctor.map (η.app X) ≫ μ.app X = 𝟙 _

/-- The triple `(T, η, μ)` of a simplicial triple as a monad on pointed simplicial sets.
See more: Schwede, Symmetric spectra, p. 149, unnumbered.
Catalogue: ht-con-multiplication-on-the-spectrum-of-a-functor-carrying-a-tripl. -/
def SimplicialTriple.toMonad (T : SimplicialTriple.{u}) : Monad PointedSSet.{u} where
  toFunctor := T.toFunctor
  η := T.η
  μ := T.μ
  assoc := T.assoc
  left_unit := T.left_unit
  right_unit := T.right_unit

/-- A based map `K ∧ L → M` of pointed simplicial sets: a map `K × L → M` sending `K ∨ L` to the
basepoint.
See more: Schwede, Symmetric spectra, p. 149, unnumbered.
Catalogue: ht-con-multiplication-on-the-spectrum-of-a-functor-carrying-a-tripl. -/
structure Pairing (K L M : PointedSSet.{u}) where
  /-- The map `(k, l) ↦ k ∧ l`. -/
  toHom : K.right ⊗ L.right ⟶ M.right
  /-- `(*, l) ↦ *`. -/
  base_left : K.hom ▷ L.right ≫ toHom = toUnit _ ≫ M.hom
  /-- `(k, *) ↦ *`. -/
  base_right : K.right ◁ L.hom ≫ toHom = toUnit _ ≫ M.hom

namespace Pairing
variable {K L M : PointedSSet.{u}}

/-- The adjoint `L → Map(K, M)` of a pairing: an `n`-simplex `l` of `L` gives the `n`-simplex
`(k, θ) ↦ φ(k, θ*l)` of `Map(K, M)`.
See more: Schwede, Symmetric spectra, p. 149, unnumbered.
Catalogue: ht-con-multiplication-on-the-spectrum-of-a-functor-carrying-a-tripl. -/
def slice (φ : Pairing K L M) : L.right ⟶ (mappingSpace K M).right where
  app n := TypeCat.ofHom fun l => by
    refine ⟨K.right ◁ SSet.yonedaEquiv.symm l ≫ φ.toHom, by
    change K.hom ▷ _ ≫ K.right ◁ SSet.yonedaEquiv.symm l ≫ φ.toHom = toUnit _ ≫ M.hom
    rw [← whisker_exchange_assoc, φ.base_left, ← Category.assoc,
      toUnit_unique (_ ≫ toUnit _) (toUnit _)]⟩
  naturality n m θ := by
    ext l
    refine Subtype.ext ?_
    change K.right ◁ SSet.yonedaEquiv.symm (L.right.map θ l) ≫ φ.toHom =
      K.right ◁ SSet.stdSimplex.map θ.unop ≫ K.right ◁ SSet.yonedaEquiv.symm l ≫ φ.toHom
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, SSet.yonedaEquiv_symm_naturality_left]
    rfl

/-- The adjoint of a pairing sends the basepoint of `L` to the basepoint of `Map(K, M)`.
See more: Schwede, Symmetric spectra, p. 149, unnumbered.
Catalogue: ht-con-multiplication-on-the-spectrum-of-a-functor-carrying-a-tripl. -/
theorem slice_base (φ : Pairing K L M) : L.hom ≫ φ.slice = (mappingSpace K M).hom := by
  ext n u
  refine Subtype.ext ?_
  change K.right ◁ SSet.yonedaEquiv.symm (L.hom.app n u) ≫ φ.toHom = toUnit _ ≫ M.hom
  rw [← SSet.yonedaEquiv_symm_comp, MonoidalCategory.whiskerLeft_comp_assoc, φ.base_right,
    ← Category.assoc, toUnit_unique (_ ≫ toUnit _) (toUnit _)]

/-- The pairing with the factors exchanged.
See more: Schwede, Symmetric spectra, p. 149, unnumbered.
Catalogue: ht-con-multiplication-on-the-spectrum-of-a-functor-carrying-a-tripl. -/
def swap (φ : Pairing K L M) : Pairing L K M where
  toHom := (β_ L.right K.right).hom ≫ φ.toHom
  base_left := by
    rw [BraidedCategory.braiding_naturality_left_assoc, φ.base_right, ← Category.assoc,
      toUnit_unique (_ ≫ toUnit _) (toUnit _)]
  base_right := by
    rw [BraidedCategory.braiding_naturality_right_assoc, φ.base_left, ← Category.assoc,
      toUnit_unique (_ ≫ toUnit _) (toUnit _)]

/-- The pairing followed by a based map `M → N`.
See more: Schwede, Symmetric spectra, p. 149, unnumbered.
Catalogue: ht-con-multiplication-on-the-spectrum-of-a-functor-carrying-a-tripl. -/
def postcomp (φ : Pairing K L M) {N : PointedSSet.{u}} (g : M ⟶ N) : Pairing K L N where
  toHom := φ.toHom ≫ g.right
  base_left := by rw [← Category.assoc, φ.base_left, Category.assoc, Under.w g]
  base_right := by rw [← Category.assoc, φ.base_right, Category.assoc, Under.w g]

end Pairing

/-- Evaluation `X × Map(X, Y) → Y`, `(x, f) ↦ f(x, id [n])` on `n`-simplices.
See more: Schwede, Symmetric spectra, p. 149, unnumbered.
Catalogue: ht-con-multiplication-on-the-spectrum-of-a-functor-carrying-a-tripl. -/
def mappingEval (X Y : PointedSSet.{u}) : X.right ⊗ (mappingSpace X Y).right ⟶ Y.right where
  app n := TypeCat.ofHom fun p =>
    (simplexHom (n := n) p.2).app n (p.1, SSet.yonedaEquiv (𝟙 _))
  naturality n m θ := by
    ext p
    have h := ConcreteCategory.congr_hom ((simplexHom (n := n) p.2).naturality θ)
      ((p.1, SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj n.unop))) :
        (X.right ⊗ SSet.stdSimplex.obj n.unop).obj n)
    have e := SSet.yonedaEquiv_naturality θ.unop (𝟙 (SSet.stdSimplex.obj n.unop))
    rw [Category.comp_id] at e
    refine Eq.trans ?_ h
    exact congrArg (fun t => ((simplexHom (n := n) p.2).app m) (X.right.map θ p.1, t)) e.symm

/-- Evaluation at the basepoint of `X` is the basepoint of `Y`.
See more: Schwede, Symmetric spectra, p. 149, unnumbered.
Catalogue: ht-con-multiplication-on-the-spectrum-of-a-functor-carrying-a-tripl. -/
theorem mappingEval_base_left (X Y : PointedSSet.{u}) :
    X.hom ▷ (mappingSpace X Y).right ≫ mappingEval X Y = toUnit _ ≫ Y.hom := by
  ext n p
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app p.2.2 n)
    ((p.1, SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj n.unop))) :
      (𝟙_ SSet.{u} ⊗ SSet.stdSimplex.obj n.unop).obj n)
  refine h.trans ?_
  exact congrArg (Y.hom.app n)
    (SSet.yonedaEquiv.symm.injective (toUnit_unique (X := SSet.stdSimplex.obj n.unop) _ _))

/-- Evaluation of the basepoint of `Map(X, Y)` is the basepoint of `Y`.
See more: Schwede, Symmetric spectra, p. 149, unnumbered.
Catalogue: ht-con-multiplication-on-the-spectrum-of-a-functor-carrying-a-tripl. -/
theorem mappingEval_base_right (X Y : PointedSSet.{u}) :
    X.right ◁ (mappingSpace X Y).hom ≫ mappingEval X Y = toUnit _ ≫ Y.hom := by
  ext n p
  exact congrArg (Y.hom.app n)
    (SSet.yonedaEquiv.symm.injective (toUnit_unique (X := SSet.stdSimplex.obj n.unop) _ _))

/-- The assembly map `R(K) ∧ L → R(M)` of an S∗-functor for a based map `φ : K ∧ L → M`: the
adjoint `L → Map(K, M)` of `φ`, then the enrichment of `R`, then evaluation; Schwede's
`R(K) ∧ L → R(K ∧ L)` is the case `φ = id`.
See more: Schwede, Symmetric spectra, p. 149, unnumbered.
Catalogue: ht-con-multiplication-on-the-spectrum-of-a-functor-carrying-a-tripl. -/
def PointedSimplicialFunctor.assembly (R : PointedSimplicialFunctor.{u}) {K L M : PointedSSet.{u}}
    (φ : Pairing K L M) : Pairing (R.toFunctor.obj K) L (R.toFunctor.obj M) where
  toHom := (R.toFunctor.obj K).right ◁ (φ.slice ≫ (R.map K M).right) ≫ mappingEval _ _
  base_left := by
    rw [← whisker_exchange_assoc, mappingEval_base_left, ← Category.assoc,
      toUnit_unique (_ ≫ toUnit _) (toUnit _)]
  base_right := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← Category.assoc, φ.slice_base,
      Under.w (R.map K M), mappingEval_base_right]

/-- The multiplication `T(K) ∧ T(L) → T(K ∧ T(L)) → T(T(K ∧ L)) → T(K ∧ L)` of a simplicial triple
(two assemblies and `μ`), followed by `T(φ)` for a based map `φ : K ∧ L → M`.
See more: Schwede, Symmetric spectra, p. 149, unnumbered.
Catalogue: ht-con-multiplication-on-the-spectrum-of-a-functor-carrying-a-tripl. -/
def SimplicialTriple.mul (T : SimplicialTriple.{u}) {K L M : PointedSSet.{u}} (φ : Pairing K L M) :
    Pairing (T.toFunctor.obj K) (T.toFunctor.obj L) (T.toFunctor.obj M) :=
  (T.assembly (M := T.toFunctor.obj M) (T.assembly φ.swap).swap).postcomp (T.μ.app M)

/-- The multiplication `T(Sᵖ) ∧ T(Sᵠ) → T(Sᵖ⁺ᵠ)` of a simplicial triple on the simplicial spheres
`Sⁿ = Δ[1]ⁿ/∂` (based at `∗`), for the concatenation `Sᵖ ∧ Sᵠ → Sᵖ⁺ᵠ` of the sphere spectrum.
See more: Schwede, Symmetric spectra, p. 149, unnumbered.
Catalogue: ht-con-multiplication-on-the-spectrum-of-a-functor-carrying-a-tripl. -/
noncomputable def SimplicialTriple.sphereMul (T : SimplicialTriple.{u}) (p q : ℕ) :
    Pairing (T.toFunctor.obj (Under.mk (SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.base p)))
      (T.toFunctor.obj (Under.mk (SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.base q)))
      (T.toFunctor.obj (Under.mk (SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.base (p + q)))) :=
  T.mul ⟨SSet.SymmetricRingSpectrum.sphereSpectrum.μ p q (p + q) rfl,
    SSet.SymmetricRingSpectrum.sphereSpectrum.μ_base_left p q (p + q) rfl,
    SSet.SymmetricRingSpectrum.sphereSpectrum.μ_base_right p q (p + q) rfl⟩

end PointedSSet

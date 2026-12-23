import Canon.AlgebraicGeometry.EllipticCurve.TateModule
import Canon.AlgebraicGeometry.Perverse.Purity
import Canon.CategoryTheory.Monoidal.Symmetric.LieObject

universe v₁ u₁ u v

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry

namespace FrobeniusModule

variable {k : Type u} [Field k] [Fintype k] {E : Type v} [Field E] [CharZero E] [IsAlgClosed E]

/-- A morphism `M → N` of modules over the Weil group: `M` and `N` are defined over the same
`F_{q^n}`, and an `E`-linear map `M.V → N.V` commutes with the geometric Frobenii, as
`H^1_c → H^1` does.
See more: Deligne, *La conjecture de Weil. II*, (3.7.1), p. 215.
Catalogue: rt-con-group-k-image-k-th-symmetric-power-cohomology-map-family-ell. -/
structure Hom (M N : FrobeniusModule k E) where
  /-- The two modules are defined over the same field `F_{q^n}`. -/
  degree_eq : M.degree = N.degree
  /-- The underlying linear map. -/
  toLinearMap : M.V →ₗ[E] N.V
  /-- It commutes with the geometric Frobenii. -/
  map_frobenius : ∀ v, toLinearMap (M.frobenius v) = N.frobenius (toLinearMap v)

/-- The image of a morphism `φ : M → N`: the subspace `φ(M.V)` of `N.V`, of the degree of `N`,
with the restriction of the Frobenius of `N`. The image is stable under that Frobenius because
`F_N ∘ φ = φ ∘ F_M` and `F_M` is onto.
See more: Deligne, *La conjecture de Weil. II*, (3.7.1), p. 215.
Catalogue: rt-con-group-k-image-k-th-symmetric-power-cohomology-map-family-ell. -/
def Hom.image {M N : FrobeniusModule k E} (φ : M.Hom N) : FrobeniusModule k E where
  V := LinearMap.range φ.toLinearMap
  degree := N.degree
  frobenius := N.frobenius.ofSubmodules _ _ (by
    rw [← LinearMap.range_comp, show (N.frobenius : N.V →ₗ[E] N.V) ∘ₗ φ.toLinearMap =
      φ.toLinearMap ∘ₗ (M.frobenius : M.V →ₗ[E] M.V) from
        LinearMap.ext fun v ↦ (φ.map_frobenius v).symm]
    exact LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _))

end FrobeniusModule

set_option linter.checkUnivs false in
/-- An `ℓ`-adic cohomology formalism over `k = F_q` with coefficients in `E`, with direct images,
symmetric powers and extension by zero. It is a `FrobeniusCohomology` together with:
* the higher direct images `R^i f_* K ∈ D(Y)` for `f : X → Y` proper and of finite presentation.
  They are sheaves (cohomology in degree `0` only at each point), and by proper base change the
  stalk at a point `x : Spec L → Y`, for `L` a finite extension of `k`, is the cohomology
  `H^i(X_x, K)` of the fibre, with its geometric Frobenius. So they are fixed by the fibres of `f`
  at these points; that they are the derived functors of `f_*` is not recorded;
* the symmetric powers `Sym^n K ∈ D(X)`, the quotient of `K^{⊗n}` by the permutations of the
  factors;
* the functoriality of the cohomology of schemes of finite type over a finite extension `L` of
  `k`: a morphism `f : Y → Z` over `L` and `φ : f^*M → K` in `D(Y)` give
  `H^i(Z ⊗_L k̄, M) → H^i(Y ⊗_L k̄, K)`;
* the extension by zero `j_! : D(Y) → D(Z)` along a quasi-compact open immersion `j : Y → Z`. It is
  the left adjoint of `j^*`, and `K ≅ j^*j_!K`. For `Z` proper over `L` this gives the cohomology
  with compact support `H^i_c(Y, K) = H^i(Z, j_!K)`, and the forget-supports map
  `H^i_c(Y, K) → H^i(Y, K)` is the restriction to `Y`. Neither depends on `j` and `Z`.
See more: Deligne, *La conjecture de Weil. II*, (3.7.1), p. 215.
Catalogue: rt-con-group-k-image-k-th-symmetric-power-cohomology-map-family-ell. -/
structure FrobeniusCohomologyWithCompactSupport (k : Type u) [Field k] [Fintype k] (E : Type v)
    [Field E] [CharZero E] [IsAlgClosed E] extends FrobeniusCohomology.{v₁, u₁} k E where
  /-- The higher direct image `R^i f_* K`, for `f` proper and of finite presentation. -/
  higherDirectImage {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] [LocallyOfFinitePresentation f]
    (K : formalism.Fiber X) (i : ℤ) : formalism.Fiber Y
  /-- Proper base change: the stalk of `R^i f_* K` at `x : Spec L → Y` is the cohomology
  `H^i(X_x ⊗_L k̄, K)` of the fibre `X_x = X ×_Y Spec L`. -/
  higherDirectImage_stalk {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    [LocallyOfFinitePresentation f] (K : formalism.Fiber X) (i : ℤ) (L : Type u) [Field L]
    [Fintype L] [Algebra k L] (x : Spec (CommRingCat.of L) ⟶ Y) :
    Nonempty (FrobeniusModule.Iso
      (cohomology L (𝟙 _) ((formalism.inverseImage x).obj (higherDirectImage f K i)) 0)
      (cohomology L (pullback.snd f x) ((formalism.inverseImage (pullback.fst f x)).obj K) i))
  /-- `R^i f_* K` is a sheaf: at a point it has no cohomology outside degree `0`. -/
  higherDirectImage_degree {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    [LocallyOfFinitePresentation f] (K : formalism.Fiber X) (i : ℤ) (L : Type u) [Field L]
    [Fintype L] [Algebra k L] (x : Spec (CommRingCat.of L) ⟶ Y) (j : ℤ) (hj : j ≠ 0) :
    Subsingleton
      (cohomology L (𝟙 _) ((formalism.inverseImage x).obj (higherDirectImage f K i)) j).V
  /-- The tensor product of `D(X)` is symmetric. -/
  [symmetric (X : Scheme.{u}) : SymmetricCategory (formalism.Fiber X)]
  /-- The symmetric power `Sym^n K`. -/
  symmetricPower {X : Scheme.{u}} (n : ℕ) (K : formalism.Fiber X) : formalism.Fiber X
  /-- The projection `K^{⊗n} → Sym^n K`. -/
  symmetricPowerπ {X : Scheme.{u}} (n : ℕ) (K : formalism.Fiber X) :
    tensorPow K n ⟶ symmetricPower n K
  /-- The projection is invariant under the exchange of the factors `i` and `i + 1`. -/
  swap_symmetricPowerπ {X : Scheme.{u}} (n : ℕ) (K : formalism.Fiber X) (i : ℕ) :
    tensorPowSwap K n i ≫ symmetricPowerπ n K = symmetricPowerπ n K
  /-- Every invariant map `K^{⊗n} → T` factors uniquely through the projection. -/
  existsUnique_symmetricPowerπ {X : Scheme.{u}} (n : ℕ) (K T : formalism.Fiber X)
    (g : tensorPow K n ⟶ T) (hg : ∀ i, tensorPowSwap K n i ≫ g = g) :
    ∃! h : symmetricPower n K ⟶ T, symmetricPowerπ n K ≫ h = g
  /-- The map `H^i(Z ⊗_L k̄, M) → H^i(Y ⊗_L k̄, K)` given by a morphism `f : Y → Z` of `L`-schemes
  of finite type and a map `f^*M → K`. -/
  cohomologyMap (L : Type u) [Field L] [Fintype L] [Algebra k L] {Y Z : Scheme.{u}}
    (s : Y ⟶ Spec (CommRingCat.of L)) (t : Z ⟶ Spec (CommRingCat.of L)) [LocallyOfFiniteType s]
    [QuasiCompact s] [LocallyOfFiniteType t] [QuasiCompact t] (f : Y ⟶ Z) (hf : f ≫ t = s)
    {M : formalism.Fiber Z} {K : formalism.Fiber Y} (φ : (formalism.inverseImage f).obj M ⟶ K)
    (i : ℤ) : (cohomology L t M i).Hom (cohomology L s K i)
  /-- The identity of `Y` and `(𝟙 Y)^*K ≅ K` give the identity of `H^i(Y, K)`. -/
  cohomologyMap_id (L : Type u) [Field L] [Fintype L] [Algebra k L] {Y : Scheme.{u}}
    (s : Y ⟶ Spec (CommRingCat.of L)) [LocallyOfFiniteType s] [QuasiCompact s]
    (K : formalism.Fiber Y) (i : ℤ) :
    (cohomologyMap L s s (𝟙 Y) (Category.id_comp s)
      ((formalism.sheaves.mapId ⟨Opposite.op Y⟩).hom.toNatTrans.app K) i).toLinearMap =
        LinearMap.id
  /-- Composition: for `g : X → Y`, `f : Y → Z`, `φ : f^*M → K` and `ψ : g^*K → N`, the map given by
  `f ∘ g` and `(f ∘ g)^*M ≅ g^*f^*M → g^*K → N` is `H^i(Z, M) → H^i(Y, K) → H^i(X, N)`. -/
  cohomologyMap_comp (L : Type u) [Field L] [Fintype L] [Algebra k L] {X Y Z : Scheme.{u}}
    (r : X ⟶ Spec (CommRingCat.of L)) (s : Y ⟶ Spec (CommRingCat.of L))
    (t : Z ⟶ Spec (CommRingCat.of L)) [LocallyOfFiniteType r] [QuasiCompact r]
    [LocallyOfFiniteType s] [QuasiCompact s] [LocallyOfFiniteType t] [QuasiCompact t]
    (g : X ⟶ Y) (hg : g ≫ s = r) (f : Y ⟶ Z) (hf : f ≫ t = s) (hgf : (g ≫ f) ≫ t = r)
    {M : formalism.Fiber Z} {K : formalism.Fiber Y} {N : formalism.Fiber X}
    (φ : (formalism.inverseImage f).obj M ⟶ K) (ψ : (formalism.inverseImage g).obj K ⟶ N) (i : ℤ) :
    (cohomologyMap L r t (g ≫ f) hgf
      ((formalism.sheaves.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app M ≫
        (formalism.inverseImage g).map φ ≫ ψ) i).toLinearMap =
      (cohomologyMap L r s g hg ψ i).toLinearMap ∘ₗ (cohomologyMap L s t f hf φ i).toLinearMap
  /-- The extension by zero `j_!` along a quasi-compact open immersion `j`. -/
  extensionByZero {Y Z : Scheme.{u}} (j : Y ⟶ Z) [IsOpenImmersion j] [QuasiCompact j] :
    formalism.Fiber Y ⥤ formalism.Fiber Z
  /-- `j_!` is left adjoint to `j^*`. -/
  extensionByZeroAdjunction {Y Z : Scheme.{u}} (j : Y ⟶ Z) [IsOpenImmersion j] [QuasiCompact j] :
    extensionByZero j ⊣ formalism.inverseImage j
  /-- `K ≅ j^*j_!K`. -/
  [isIso_unit {Y Z : Scheme.{u}} (j : Y ⟶ Z) [IsOpenImmersion j] [QuasiCompact j] :
    IsIso (extensionByZeroAdjunction j).unit]
  /-- `H^i(Z, j_!K)` and its restriction to `H^i(Y, K)` do not depend on the open immersion `j` of
  `Y` into a scheme `Z` proper over `L`. -/
  exists_iso_extensionByZero (L : Type u) [Field L] [Fintype L] [Algebra k L] {Y Z Z' : Scheme.{u}}
    (s : Y ⟶ Spec (CommRingCat.of L)) (t : Z ⟶ Spec (CommRingCat.of L))
    (t' : Z' ⟶ Spec (CommRingCat.of L)) [LocallyOfFiniteType s] [QuasiCompact s] [IsProper t]
    [IsProper t'] (j : Y ⟶ Z) [IsOpenImmersion j] [QuasiCompact j] (hj : j ≫ t = s) (j' : Y ⟶ Z')
    [IsOpenImmersion j'] [QuasiCompact j'] (hj' : j' ≫ t' = s) (K : formalism.Fiber Y) (i : ℤ) :
    ∃ α : FrobeniusModule.Iso (cohomology L t ((extensionByZero j).obj K) i)
        (cohomology L t' ((extensionByZero j').obj K) i),
      ∀ v, (cohomologyMap L s t' j' hj'
          (inv ((extensionByZeroAdjunction j').unit.app K)) i).toLinearMap (α.toLinearEquiv v) =
        (cohomologyMap L s t j hj
          (inv ((extensionByZeroAdjunction j).unit.app K)) i).toLinearMap v

namespace FrobeniusCohomologyWithCompactSupport

variable {k : Type u} [Field k] [Fintype k] {E : Type v} [Field E] [CharZero E] [IsAlgClosed E]

/-- The tensor product of `D(X)` is symmetric. -/
instance (H : FrobeniusCohomologyWithCompactSupport.{v₁, u₁} k E) (X : Scheme.{u}) :
    SymmetricCategory (H.formalism.Fiber X) :=
  H.symmetric X

/-- The sheaf `Sym^n R^1 f_* Q_ℓ` on `S₀` of a family of elliptic curves `f : E₀ → S₀`. The family
is an elliptic curve `A` over `S₀`, with `f = A.obj.X.hom`.
See more: Deligne, *La conjecture de Weil. II*, (3.7.1), p. 215.
Catalogue: rt-con-group-k-image-k-th-symmetric-power-cohomology-map-family-ell. -/
def ellipticSymmetricPower (H : FrobeniusCohomologyWithCompactSupport.{v₁, u₁} k E)
    {S : Scheme.{u}} (A : Scheme.EllipticCurve S) (n : ℕ) : H.formalism.Fiber S :=
  haveI : IsProper A.obj.X.hom := A.property.1
  haveI : SmoothOfRelativeDimension 1 A.obj.X.hom := A.property.2.1
  haveI : Smooth A.obj.X.hom := SmoothOfRelativeDimension.smooth 1 _
  H.symmetricPower n (H.higherDirectImage A.obj.X.hom (𝟙_ _) 1)

/-- The unit `K → j^*j_!K` is an isomorphism. -/
instance (H : FrobeniusCohomologyWithCompactSupport.{v₁, u₁} k E) {Y Z : Scheme.{u}} (j : Y ⟶ Z)
    [IsOpenImmersion j] [QuasiCompact j] : IsIso (H.extensionByZeroAdjunction j).unit :=
  H.isIso_unit j

/-- The forget-supports map `H^i_c(Y ⊗_L k̄, K) → H^i(Y ⊗_L k̄, K)`, for an open immersion `j` of
`Y` into a scheme `Z` proper over `L`: here `H^i_c(Y, K)` is `H^i(Z, j_!K)`, and the map is the
restriction to `Y`. It does not depend on `j` (`exists_iso_extensionByZero`).
See more: Deligne, *La conjecture de Weil. II*, (3.7.1), p. 215.
Catalogue: rt-con-group-k-image-k-th-symmetric-power-cohomology-map-family-ell. -/
noncomputable def forgetSupports (H : FrobeniusCohomologyWithCompactSupport.{v₁, u₁} k E)
    (L : Type u) [Field L] [Fintype L] [Algebra k L] {Y Z : Scheme.{u}} (j : Y ⟶ Z)
    [IsOpenImmersion j] [QuasiCompact j] (t : Z ⟶ Spec (CommRingCat.of L)) [IsProper t]
    (K : H.formalism.Fiber Y) (i : ℤ) :
    (H.cohomology L t ((H.extensionByZero j).obj K) i).Hom (H.cohomology L (j ≫ t) K i) :=
  H.cohomologyMap L (j ≫ t) t j rfl (inv ((H.extensionByZeroAdjunction j).unit.app K)) i

/-- Deligne's `k^{(n)}` for a family of elliptic curves `f : E₀ → S₀` over `F_q`: the image of the
forget-supports map `H^1_c(S, Sym^n R^1 f_* Q_ℓ) → H^1(S, Sym^n R^1 f_* Q_ℓ)`, where
`S = S₀ ⊗ F̄_q`, with its geometric Frobenius `F_q`. The family is an elliptic curve `A` over `S₀`,
with `f = A.obj.X.hom`, and `j : S₀ → Z` is an open immersion into a scheme proper over `F_q`; for
a curve `S₀` one takes its smooth compactification `S̄₀`, and `k^{(n)}` does not depend on `j`.
Deligne also describes it as `H^1(S̄, j_* Sym^n R^1 f_* Q_ℓ)`; the formalism has no `j_*`, so that
is not expressible here.
See more: Deligne, *La conjecture de Weil. II*, (3.7.1), p. 215.
Catalogue: rt-con-group-k-image-k-th-symmetric-power-cohomology-map-family-ell. -/
noncomputable def parabolicSymmetricPowerCohomology
    (H : FrobeniusCohomologyWithCompactSupport.{v₁, u₁} k E) {S Z : Scheme.{u}} (j : S ⟶ Z)
    [IsOpenImmersion j] [QuasiCompact j] (t : Z ⟶ Spec (CommRingCat.of k)) [IsProper t]
    (A : Scheme.EllipticCurve S) (n : ℕ) : FrobeniusModule k E :=
  (H.forgetSupports k j t (H.ellipticSymmetricPower A n) 1).image

end FrobeniusCohomologyWithCompactSupport

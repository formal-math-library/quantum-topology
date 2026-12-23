import Canon.AlgebraicGeometry.FarguesFontaine.BeilinsonDrinfeld.Schubert

universe u

open CategoryTheory PeriodSheaf LaurentPolynomial

noncomputable section

/-- `𝔾_m` over a ring `O`, the group functor `R ↦ Rˣ` on commutative `O`-algebras. -/
local notation "𝔾ₘ[" O "]" => forget₂ (CommAlgCat O) CommRingCat ⋙
  forget₂ CommRingCat CommMonCat ⋙ forget₂ CommMonCat MonCat ⋙ MonCat.units

namespace Units

variable (R : Type*) {B : Type*} [CommRing R] [CommRing B] [Algebra R B]

/-- The degree of a point `u ∈ Bˣ` of `Gr_{𝔾_m} = Bˣ / B⁺ˣ` (`B⁺ = R`): the relative position
of the lattice `u⁻¹ B⁺` (`Submodule.relativePosition`), so `ξ⁻¹ ↦ 1` when `B⁺` is a discrete
valuation ring with uniformiser `ξ`, and at a geometric point with untilts of multiplicities `mᵢ`
the degree of `∏ ξᵢ^{-nᵢ}` is `∑ mᵢ nᵢ`. Library sign, as the canonical section `[1] = ξ⁻¹`.
See more: fargues-scholze-geometrization, (VI.3.1), p. 202.
Catalogue: nt-con-locally-constant-degree-function-on-grm-bar-divd. -/
def relativeDegree (u : Bˣ) : ℤ := (Submodule.span R {((u⁻¹ : Bˣ) : B)}).relativePosition

end Units

namespace AlgebraicGroup

variable {O : Type u} [CommRing O] (G : CommAlgCat.{u} O ⥤ GrpCat.{u}) (lam : 𝔾ₘ[O] ⟶ G)
  (R : CommAlgCat.{u} O)

/-- The orbit map `g ↦ λ(t) g λ(t)⁻¹ ∈ G(R[t, t⁻¹])` of a cocharacter `λ : 𝔾_m → G` at the
universal unit `t`; by Yoneda, the morphism `𝔾_{m,R} → G_R`, `t ↦ ad(λ(t)) g`.
See more: fargues-scholze-geometrization, p. 201, prose.
Catalogue: nt-con-parabolic-subgroup-and-levi-decomposition-associated-to-a-on. -/
def cocharacterOrbitMap : G.obj R →* G.obj (CommAlgCat.of O R[T;T⁻¹]) :=
  (MulAut.conj ((lam.app (CommAlgCat.of O R[T;T⁻¹])).hom (isUnit_T 1).unit)).toMonoidHom.comp
    (G.map (CommAlgCat.ofHom (IsScalarTower.toAlgHom O R R[T;T⁻¹]))).hom

/-- The parabolic `P_λ = P_λ^+ = {g | lim_{t → 0} λ(t) g λ(t)⁻¹ exists}`: the `g ∈ G(R)` whose
orbit map extends from `𝔾_{m,R}` to `𝔸¹_R`, i.e. comes from `G(R[t])`; Lie algebra
`(Lie G)^{λ ≥ 0}` for split reductive `G`.
See more: fargues-scholze-geometrization, p. 201, prose.
Catalogue: nt-con-parabolic-subgroup-and-levi-decomposition-associated-to-a-on. -/
def parabolicOfCocharacter : Subgroup (G.obj R) :=
  (G.map (CommAlgCat.ofHom ((Polynomial.toLaurentAlg (R := R)).restrictScalars O))).hom.range.comap
    (cocharacterOrbitMap G lam R)

/-- The Levi `M_λ = Cent_G(λ)`: the `g ∈ G(R)` whose image in `G(S)` commutes with `λ(t)` for
every `R`-algebra `S` and `t ∈ Sˣ`; Lie algebra `(Lie G)^{λ = 0}` for split reductive `G`.
See more: fargues-scholze-geometrization, p. 201, prose.
Catalogue: nt-con-parabolic-subgroup-and-levi-decomposition-associated-to-a-on. -/
def leviOfCocharacter : Subgroup (G.obj R) where
  carrier := {g | ∀ (S : CommAlgCat.{u} O) (f : R ⟶ S) (t : (S : Type u)ˣ),
    Commute ((G.map f).hom g) ((lam.app S).hom t)}
  one_mem' S f t := by rw [map_one]; exact Commute.one_left _
  mul_mem' ha hb S f t := by rw [map_mul]; exact (ha S f t).mul_left (hb S f t)
  inv_mem' ha S f t := by rw [map_inv]; exact (ha S f t).inv_left

/-- The unipotent radical `U_λ = {g | lim_{t → 0} λ(t) g λ(t)⁻¹ = 1}` of `P_λ`: the orbit map
extends to `h ∈ G(R[t])` with `h(0) = 1`; Lie algebra `(Lie G)^{λ > 0}` for split reductive `G`.
See more: fargues-scholze-geometrization, p. 201, prose.
Catalogue: nt-con-parabolic-subgroup-and-levi-decomposition-associated-to-a-on. -/
def unipotentRadicalOfCocharacter : Subgroup (G.obj R) :=
  ((G.map (CommAlgCat.ofHom ((Polynomial.aeval (0 : R)).restrictScalars O))).hom.ker.map
    (G.map (CommAlgCat.ofHom ((Polynomial.toLaurentAlg (R := R)).restrictScalars O))).hom).comap
    (cocharacterOrbitMap G lam R)

variable {G} {H : CommAlgCat.{u} O ⥤ GrpCat.{u}} {Ξ κ : Type*} [AddCommGroup Ξ]
  (χ : Ξ → (H ⟶ 𝔾ₘ[O])) (b : Module.Basis κ ℤ Ξ) {A : Type u} [CommRing A] [Algebra O A]
  {ξ : A} {X : Type*} {Ax : X → Type u} [∀ x, CommRing (Ax x)] [∀ x, Algebra O (Ax x)]
  {ξx : ∀ x, Ax x}
  (f : ∀ x, BDivPlus (Ideal.span {ξ}) →ₐ[O] BDivPlus (Ideal.span {ξx x}))
  (hf : ∀ x, f x (algebraMap A _ ξ) = algebraMap (Ax x) _ (ξx x))

/-- The locally constant function `Gr_{M̄,Div^d} → X_*(M̄) = Hom(X*(M̄), ℤ)` of (VI.3.1), for the
split torus `H = M̄` (or `M`, `P`, through their characters): at the geometric point `x`,
`⟨χ(b i), deg g⟩` is the degree of `χ(b i)(g_x) ∈ B_xˣ`, which sums the relative positions at the
untilts of `x` with multiplicities; on representatives `g ∈ LH(S)`.
See more: fargues-scholze-geometrization, (VI.3.1), p. 202.
Catalogue: nt-con-locally-constant-degree-function-on-grm-bar-divd. -/
def cocenterDegree (g : H.obj (CommAlgCat.of O (BDiv ξ))) (x : X) : Module.Dual ℤ Ξ :=
  b.constr ℤ fun i => Units.relativeDegree (BDivPlus (Ideal.span {ξx x})) (B := BDiv (ξx x))
    (((χ (b i)).app (CommAlgCat.of O (BDiv (ξx x)))).hom
      ((H.map (CommAlgCat.ofHom (bDivMap (f x) (hf x)))).hom g))

/-- `deg : Gr_{T,Div^d_Y} → ℤ`: the map `Gr_T → X_*(T)`
(`cocenterDegree` for the torus `T`, `Ξ = X*(T)`) paired with `2ρ = ∑_{α > 0} α`.
See more: fargues-scholze-geometrization, p. 217, prose, within Proposition VI.7.4.
Catalogue: nt-not-degree-map-deg-gr-t-div-d-y-z. -/
def torusDegree {ι N : Type*} [AddCommGroup N] {P : RootPairing ι ℤ Ξ N} (bs : P.Base)
    (g : H.obj (CommAlgCat.of O (BDiv ξ))) (x : X) : ℤ :=
  cocenterDegree χ b f hf g x (∑ᶠ (i) (_ : bs.IsPos i), P.root i)

/-- `deg_P : Gr_{M,Div^d_Y} → ℤ` for `P = P_λ` with Levi `H = M`: `Gr_M → X_*(M̄)` paired with
`η = 2ρ_G - 2ρ_M ∈ X*(M̄)`. `η` is determined by `_hη`: `r : X*(M̄) → X*(T)` is the injective
restriction along the torus `j : T → M` (`_hr`, `_hr_inj`), and `r η` is the sum of the roots `α`
with `⟨α, λ⟩ > 0` (those of `U_λ`), which is `2ρ_G - 2ρ_M` when `B ⊆ P_λ`.
See more: fargues-scholze-geometrization, §VI.7.1, unnumbered.
Catalogue: nt-def-degree-function-deg-p-for-a-parabolic. -/
def parabolicDegree {T : CommAlgCat.{u} O ⥤ GrpCat.{u}} (j : T ⟶ H) {ΞT ι N : Type*}
    [AddCommGroup ΞT] [AddCommGroup N] (χT : ΞT → (T ⟶ 𝔾ₘ[O])) (P : RootPairing ι ℤ ΞT N)
    (lam : N) (r : Ξ →ₗ[ℤ] ΞT) (_hr : ∀ e, j ≫ χ e = χT (r e))
    (_hr_inj : Function.Injective r) (η : Ξ)
    (_hη : r η = ∑ᶠ (i) (_ : 0 < P.toLinearMap (P.root i) lam), P.root i)
    (g : H.obj (CommAlgCat.of O (BDiv ξ))) (x : X) : ℤ :=
  cocenterDegree χ b f hf g x η

/-- The semi-infinite stratum `Gr^ν_{P_λ,Div^d} ⊆ Gr_{P_λ,Div^d}` (in `Gr_{G,Div^d}`), `H = M_λ`
with `j : M_λ → G` injective with image `leviOfCocharacter G lam R` at every `R` (`_hj_inj`,
`_hj`), `χ, b` the characters of `M̄_λ`: the classes of `g ∈ P_λ(B)` whose Levi component
`lim_{t → 0} λ(t) g λ(t)⁻¹ = j m` has degree `ν` at every geometric point.
See more: fargues-scholze-geometrization, p. 202, unnumbered.
Catalogue: nt-def-semi-infinite-orbit. -/
def semiInfiniteStratum (j : H ⟶ G) (_hj_inj : ∀ R, Function.Injective (j.app R).hom)
    (_hj : ∀ R, (j.app R).hom.range = leviOfCocharacter G lam R) (ν : Module.Dual ℤ Ξ) :
    Set (BeilinsonDrinfeldGrassmannianDiv G ξ) :=
  QuotientGroup.mk '' {g | ∃ (h : G.obj (CommAlgCat.of O (Polynomial (BDiv ξ))))
    (m : H.obj (CommAlgCat.of O (BDiv ξ))),
    (G.map (CommAlgCat.ofHom ((Polynomial.toLaurentAlg
      (R := CommAlgCat.of O (BDiv ξ))).restrictScalars O))).hom h =
        cocharacterOrbitMap G lam (CommAlgCat.of O (BDiv ξ)) g ∧
    (G.map (CommAlgCat.ofHom ((Polynomial.aeval
      (0 : CommAlgCat.of O (BDiv ξ))).restrictScalars O))).hom h = (j.app _).hom m ∧
    ∀ x, cocenterDegree χ b f hf m x = ν}

variable (G) {Λ : Type*}

/-- The semi-infinite orbit `S_ν = LU_λ · [ν] ⊆ Gr_{G,Div¹}` (library sign `[ν] = ν(ξ)⁻¹`).
See more: fargues-scholze-geometrization, p. 205, prose.
Catalogue: nt-con-semi-infinite-orbit-in-the-witt-vector-affine-grassmannian. -/
def semiInfiniteOrbitDiv (ι : Λ → (𝔾ₘ[O] ⟶ G)) (ν : Λ) (ξ : A) :
    Set (BeilinsonDrinfeldGrassmannianDiv G ξ) :=
  {y | ∃ v ∈ unipotentRadicalOfCocharacter G lam (CommAlgCat.of O (BDiv ξ)),
    y = QuotientGroup.mk (v * (cocharacterAt G ι ν ξ)⁻¹)}

end AlgebraicGroup

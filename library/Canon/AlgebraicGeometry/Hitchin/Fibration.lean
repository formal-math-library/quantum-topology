import Canon.RepresentationTheory.Endoscopy.AffineSpringer
import Canon.AlgebraicGeometry.Curve.Genus
import Canon.AlgebraicGeometry.Perverse.Basic
import Canon.AlgebraicGeometry.Stack.BunG
import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.OrderOfVanishing
import Mathlib.CategoryTheory.Limits.Shapes.Images
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.RingTheory.Length

noncomputable section

universe u

open CategoryTheory Limits Order

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- The degree `deg E = Σ_z [κ(z) : k] E(z)` of a divisor `E` on a curve `π : X → Spec k`
(`0` on an infinite support, which never occurs on a quasi-compact `X`).
See more: ngo-lemme-fondamental, §8.6.4.
Catalogue: nt-con-choice-of-a-line-bundle-d-on-x-of-large-degree-for-the-hitch. -/
def AlgebraicCycle.degree (π : X ⟶ Spec (.of k)) (E : AlgebraicCycle X ℤ) : ℤ :=
  ∑ᶠ z : X, (π.residueDegree z : ℤ) * E z

namespace Scheme.IdealSheafData

/-- The multiplicity `length_{O_{X,v}} (O_{X,v} / I_v)` at `v` of the closed subscheme cut out
by `I` (the same for every affine open `U ∋ v`; `⊤` if `O_{X,v}/I_v` has infinite length).
See more: ngo-lemme-fondamental, p. 158, prose.
Catalogue: nt-not-local-degree-rhg-v-ah-of-the-discrepancy-divisor-at-a-place. -/
def multiplicityAt (I : X.IdealSheafData) (v : X) : ℕ∞ :=
  ⨆ (U : X.affineOpens) (h : v ∈ U.1), Module.length (X.presheaf.stalk v)
    (X.presheaf.stalk v ⧸ (I.ideal U).map (X.presheaf.germ U.1 v h).hom)

/-- `r^G_{H,v}(a_H) = deg_v (a_H^* R^G_{H,D})`: the multiplicity at `v` of the pullback of the
discrepancy divisor `R = R^G_{H,D} ⊆ c_{H,D}` along `a_H : X → c_{H,D}`, so that
`r^G_H(D) = Σ_v deg(v) r^G_{H,v}(a_H)`.
See more: ngo-lemme-fondamental, p. 158, prose.
Catalogue: nt-not-local-degree-rhg-v-ah-of-the-discrepancy-divisor-at-a-place. -/
def pullbackLocalDegree {C : Scheme.{u}} (R : C.IdealSheafData) (aH : X ⟶ C) (v : X) : ℕ∞ :=
  (R.comap aH).multiplicityAt v

end Scheme.IdealSheafData

variable (k) in
/-- A line bundle `D = O_X(E)` for the Hitchin fibrations of §8.6 on a proper smooth
geometrically connected curve `X` over `k`, at the place `v`: `E` is a divisor, `D = D'^{⊗2}`
(`E = 2E' + div f`), `D` has a global section not vanishing at `v`, `deg D > rN + 2g` with
`g = p_a(X)` the arithmetic genus (the genus of `X`, `X` being geometrically connected), and
`δ_H(a_H) < δ^bad_H(D)`.
See more: ngo-lemme-fondamental, §8.6.4.
Catalogue: nt-con-choice-of-a-line-bundle-d-on-x-of-large-degree-for-the-hitch. -/
structure HitchinLineBundle [X.Over (Spec (.of k))] [IsIntegral X] [IsLocallyNoetherian X]
    [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    [GeometricallyConnected (X ↘ Spec (.of k))]
    (v : X) (r N δ : ℕ) (δBad : AlgebraicCycle X ℤ → ℕ) where
  /-- The divisor `E` with `D = O_X(E)`. -/
  divisor : AlgebraicCycle X ℤ
  /-- `E` is supported in codimension one (on closed points). -/
  coheight_eq_one : ∀ z, divisor z ≠ 0 → coheight z = 1
  /-- `D = D'^{⊗2}`: `E - 2E' = div f` for a divisor `E'` and `f ∈ k(X)^×`. -/
  exists_sqrt : ∃ (E' : AlgebraicCycle X ℤ) (f : X.functionField), f ≠ 0 ∧
    ∀ z, divisor z = 2 * E' z + Scheme.ord f z
  /-- A section `s ∈ Γ(X, D)` (`div s + E ≥ 0`) not vanishing at `v`. -/
  exists_section : ∃ s : X.functionField, s ≠ 0 ∧
    (∀ z, 0 ≤ Scheme.ord s z + divisor z) ∧ Scheme.ord s v + divisor v = 0
  /-- `deg D > rN + 2g`, `g = p_a(X)`. -/
  degree_gt : ((r * N + 2 * Scheme.arithmeticGenus k X : ℕ) : ℤ) <
    AlgebraicCycle.degree (X ↘ Spec (.of k)) divisor
  /-- `δ_H(a_H) < δ^bad_H(D)`. -/
  delta_lt : δ < δBad divisor

variable {S : Scheme.{u}} (p : X ⟶ S)

/-- An auxiliary group `J̆_a` for `J_a`: a smooth commutative group scheme of finite type over
`X` with a homomorphism `J̆_a → J_a` that is an isomorphism over a nonempty open `U ⊆ X`.
See more: ngo-lemme-fondamental, §8.4.1.
Catalogue: nt-con-a-general-auxiliary-group-scheme-j-a-and-its-picard-stack-p. -/
structure AuxiliaryGroupScheme (J : Over X) [GrpObj J] where
  /-- The group scheme `J̆_a → X`. -/
  grp : Over X
  /-- The group structure of `J̆_a`. -/
  [grpObj : GrpObj grp]
  /-- `J̆_a` is commutative. -/
  [isCommMonObj : IsCommMonObj grp]
  /-- `J̆_a → X` is smooth. -/
  smooth : Smooth grp.hom
  /-- `J̆_a → X` is locally of finite type. -/
  locallyOfFiniteType : LocallyOfFiniteType grp.hom
  /-- `J̆_a → X` is quasi-compact (with the above: of finite type). -/
  quasiCompact : QuasiCompact grp.hom
  /-- The homomorphism `J̆_a → J_a`. -/
  hom : grp ⟶ J
  /-- `J̆_a → J_a` is a homomorphism of group schemes. -/
  [isMonHom : IsMonHom hom]
  /-- The open `U` over which `J̆_a → J_a` is an isomorphism. -/
  opens : X.Opens
  /-- `U` is nonempty. -/
  opens_ne_bot : opens ≠ ⊥
  /-- The base change of `J̆_a → J_a` to `U` is an isomorphism. -/
  isIso_restrict : IsIso ((Over.pullback opens.ι).map hom)

attribute [instance] AuxiliaryGroupScheme.grpObj AuxiliaryGroupScheme.isCommMonObj
  AuxiliaryGroupScheme.isMonHom

/-- The Picard stack `P̆_a = P(J̆_a)` of `J̆_a`-torsors on `X` (over `Sch/S`, `S = Spec k`).
See more: ngo-lemme-fondamental, §8.4.1.
Catalogue: nt-con-a-general-auxiliary-group-scheme-j-a-and-its-picard-stack-p. -/
abbrev AuxiliaryGroupScheme.picardStack {J : Over X} [GrpObj J] (A : AuxiliaryGroupScheme J) :
    Type (u + 1) :=
  Bun p A.grp

end AlgebraicGeometry

namespace CategoryTheory

variable {L : Type*} [Field L] {C : Type*} [Category* C] [Preadditive C] [Linear L C]
  {Γ : Type*} [CommGroup Γ] [Fintype Γ] {K : C}

/-- The `κ`-isotypic projector `e_κ = |Γ|⁻¹ Σ_γ κ(γ)⁻¹ ρ(γ)` of a finite abelian
group `Γ` acting on `K` through `ρ`, for a character `κ : Γ → L^×`.
See more: ngo-lemme-fondamental, p. 156-157, démonstration de §8.5 (unnumbered, with restriction
§8.5.2).
Catalogue: nt-con-the-isotypic-and-stable-perverse-cohomology-sheaves-on-the-g. -/
def isotypicProjector (ρ : Γ →* Aut K) (κ : Γ →* Lˣ) : K ⟶ K :=
  (Fintype.card Γ : L)⁻¹ • ∑ γ, ((κ γ⁻¹ : Lˣ) : L) • (ρ γ).hom

/-- The `κ`-isotypic part `K_κ = im(e_κ)` of `K`; for `κ = 1` the stable part `K^st`.
See more: ngo-lemme-fondamental, p. 156-157, démonstration de §8.5 (unnumbered, with restriction
§8.5.2).
Catalogue: nt-con-the-isotypic-and-stable-perverse-cohomology-sheaves-on-the-g. -/
def isotypicImage [HasImages C] (ρ : Γ →* Aut K) (κ : Γ →* Lˣ) : C :=
  image (isotypicProjector ρ κ)

namespace Triangulated.TStructure

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [IsTriangulated C] (t : TStructure C) [HasImages t.heart.FullSubcategory]
  {E : Type*} [Category* E]

/-- `(ᵖH^n F)_κ`, the `κ`-isotypic part of the perverse cohomology `ᵖH^n F` under `ρ`.
See more: ngo-lemme-fondamental, p. 156-157, démonstration de §8.5 (unnumbered, with restriction
§8.5.2).
Catalogue: nt-con-the-isotypic-and-stable-perverse-cohomology-sheaves-on-the-g. -/
def isotypicPerverseCohomology (F : C) (n : ℤ) (ρ : Γ →* Aut ((t.homology n).obj F))
    (κ : Γ →* Lˣ) : C :=
  (isotypicImage ρ κ).obj

/-- `K^n_κ = ν̃^*(ᵖH^n(f̃_{ani,*}Q̄_ℓ))_κ` on `Ã^good_H`, for `F = f̃_{ani,*}Q̄_ℓ`
on `Ã^ani`.
See more: ngo-lemme-fondamental, p. 156-157, démonstration de §8.5 (unnumbered, with restriction
§8.5.2).
Catalogue: nt-con-the-isotypic-and-stable-perverse-cohomology-sheaves-on-the-g. -/
def perverseIsotypicSheaf (ν : C ⥤ E) (F : C)
    (ρ : ∀ n : ℤ, Γ →* Aut ((t.homology n).obj F)) (κ : Γ →* Lˣ) (n : ℤ) : E :=
  ν.obj (t.isotypicPerverseCohomology F n (ρ n) κ)

/-- `K^n_{H,st} = ᵖH^{n-2r}(f̃_{H,ani,*}Q̄_ℓ)^st(-r)`, `r = r^G_H(D)`, `tate m` the
twist `(m)`.
The page prints the degree `n+2r`. We read the sign as a likely misprint: Théorème 6.4.2 matches `K^n_κ` with
degree `n-2r`, and only then is `K^n_{H,st}` pure of weight `n`, as §8.5.2 says.
See more: ngo-lemme-fondamental, p. 156-157, démonstration de §8.5 (unnumbered, with restriction
§8.5.2).
Catalogue: nt-con-the-isotypic-and-stable-perverse-cohomology-sheaves-on-the-g. -/
def perverseStableSheaf (tate : ℤ → C ⥤ C) (F : C)
    (ρ : ∀ n : ℤ, Γ →* Aut ((t.homology n).obj F)) (r : ℕ) (n : ℤ) : C :=
  (tate (-(r : ℤ))).obj
    (t.isotypicPerverseCohomology F (n - 2 * r) (ρ (n - 2 * r)) (1 : Γ →* Lˣ))

/-- `L^n_κ = K^n_κ|_Ũ`, for `j : Ũ → Ã^good_H` the dense open and `j^*` its restriction.
See more: ngo-lemme-fondamental, p. 156-157, démonstration de §8.5 (unnumbered, with restriction
§8.5.2).
Catalogue: nt-con-the-isotypic-and-stable-perverse-cohomology-sheaves-on-the-g. -/
def perverseIsotypicLocalSystem {E' : Type*} [Category* E'] (j : E ⥤ E') (ν : C ⥤ E) (F : C)
    (ρ : ∀ n : ℤ, Γ →* Aut ((t.homology n).obj F)) (κ : Γ →* Lˣ) (n : ℤ) : E' :=
  j.obj (t.perverseIsotypicSheaf ν F ρ κ n)

/-- `L^n_{H,st} = K^n_{H,st}|_Ũ`, for `j^*` the restriction to the dense open `Ũ ⊆ Ã^good_H`.
See more: ngo-lemme-fondamental, p. 156-157, démonstration de §8.5 (unnumbered, with restriction
§8.5.2).
Catalogue: nt-con-the-isotypic-and-stable-perverse-cohomology-sheaves-on-the-g. -/
def perverseStableLocalSystem (j : C ⥤ E) (tate : ℤ → C ⥤ C) (F : C)
    (ρ : ∀ n : ℤ, Γ →* Aut ((t.homology n).obj F)) (r : ℕ) (n : ℤ) : E :=
  j.obj (t.perverseStableSheaf (L := L) tate F ρ r n)

end Triangulated.TStructure

end CategoryTheory

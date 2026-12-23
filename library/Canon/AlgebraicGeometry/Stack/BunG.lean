import Canon.AlgebraicGeometry.Group.Reductive.Pinning
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
import Mathlib.CategoryTheory.Sites.Sheaf

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace HopfAlgebra.SplitReductiveGroup

variable {k : Type*} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
  [Module.Finite ℤ Y] (G : SplitReductiveGroup k H ι X Y) (b : G.rootDatum.Base)

/-- `2ρ ∈ X^*(T)`, the sum of the positive roots for the base `b` (the Borel `B ⊇ T`).
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.3.1, unnumbered.
Catalogue: rt-not-split-reductive-group-g-maximal-unipotent-u-borel-b. -/
def twoRho : X := ∑ᶠ (i) (_ : b.IsPos i), G.rootDatum.root i

/-- `2ρ̌ ∈ X_*(T)`, the sum of the positive coroots; `⟨α, 2ρ̌⟩ = 2` for `α` simple.
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.3.1, unnumbered.
Catalogue: rt-not-split-reductive-group-g-maximal-unipotent-u-borel-b. -/
def twoRhoCheck : Y := ∑ᶠ (i) (_ : b.IsPos i), G.rootDatum.coroot i

/-- The orbit `t ↦ λ(t) g λ(t)⁻¹ ∈ G(R[t^±])` of `g ∈ G(R)` under `λ = 2ρ̌ : 𝔾_m → T`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.3.1, unnumbered.
Catalogue: rt-not-split-reductive-group-g-maximal-unipotent-u-borel-b. -/
def conjTwoRhoCheck {R : Type*} [CommRing R] [Algebra k R] (g : Points k H R) :
    Points k H (LaurentPolynomial R) :=
  let l := torusPoint (G.torus : H →ₐ[k] AddMonoidAlgebra k X)
    (cocharacterPoint (G.rootDatum.toLinearMap.flip (G.twoRhoCheck b)) (universalUnit R))
  l * pointsMap k H (IsScalarTower.toAlgHom k R (LaurentPolynomial R)) g * l⁻¹

/-- The Borel subgroup `B(R) ⊆ G(R)` of the positive roots of `b`: the `g` for which
`lim_{t → 0} λ(t) g λ(t)⁻¹` exists, i.e. the orbit `H → R[t^±]` factors through `R[t]`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.3.1, unnumbered.
Catalogue: rt-not-split-reductive-group-g-maximal-unipotent-u-borel-b. -/
def borel (R : Type*) [CommRing R] [Algebra k R] : Set (Points k H R) :=
  {g | ∃ φ : H → Polynomial R, ∀ h : H,
    Polynomial.toLaurent (φ h) = (G.conjTwoRhoCheck b g).val.ofConv h}

/-- The maximal unipotent subgroup `U(R) ⊆ B(R)`, the unipotent radical of `B`: the `g` with
`lim_{t → 0} λ(t) g λ(t)⁻¹ = 1`, i.e. the extension to `R[t]` is the counit at `t = 0`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.3.1, unnumbered.
Catalogue: rt-not-split-reductive-group-g-maximal-unipotent-u-borel-b. -/
def unipotentRadical (R : Type*) [CommRing R] [Algebra k R] : Set (Points k H R) :=
  {g | ∃ φ : H → Polynomial R, ∀ h : H,
    Polynomial.toLaurent (φ h) = (G.conjTwoRhoCheck b g).val.ofConv h ∧
      (φ h).eval 0 = algebraMap k R (Coalgebra.counit h)}

/-- `δ_G = b_G = dim Bun_G = (g - 1) dim G` for a curve of genus `g` (negative for `g = 0`), where
`dim G = rank X^*(T) + |Φ|` is the dimension of the big cell `U⁻ × T × U`.
See more: glc-ii-kac-moody-fle, §17.2.2.
See more: ben-zvi-sakellaridis-venkatesh-relative, §14.1, unnumbered (also recalled in §14.2).
See more: ben-zvi-sakellaridis-venkatesh-relative, equation (10.4).
Catalogue: rt-def-dimension-formula-bun-g. -/
def dimBunG (g : ℕ) : ℤ := ((g : ℤ) - 1) * (Module.finrank ℤ X + Nat.card G.roots : ℕ)

/-- `δ_{N_{ρ(ω_X)}} = dim Bun_{N, ρ(ω_X)} = (g - 1)(dim N - ⟨2ρ, 2ρ̌⟩)`: the root subgroup `U_α`
twisted by `ρ(ω_X)` is the line bundle `ω_X^{⟨α, ρ̌⟩}`, whose `Bun` has dimension `-χ`.
See more: glc-ii-kac-moody-fle, §9.6.5.
Catalogue: rt-not-dimension-moduli-stack-twisted-n-bundles. -/
def dimBunNTwisted (g : ℕ) : ℤ :=
  ((g : ℤ) - 1) * ((Nat.card {i // b.IsPos i} : ℤ) -
    G.rootDatum.toLinearMap (G.twoRho b) (G.twoRhoCheck b))

end HopfAlgebra.SplitReductiveGroup

namespace AlgebraicGeometry

/-- An fppf `𝒢`-torsor over `Y`, for a group scheme `𝒢` over `Z`: `π : P → Y` with a `𝒢`-action
(left, `ModObj`) preserving `π`, such that `(g, p) ↦ (g p, p) : 𝒢 ×_Z P → P ×_Y P` is an
isomorphism, and `π` satisfies the fppf covering condition of the source.
See more: ben-zvi-sakellaridis-venkatesh-relative, §10.1.5.
Catalogue: rt-def-moduli-stack-g-bundles-4. -/
structure Scheme.Torsor {Z : Scheme.{u}} (𝒢 : Over Z) [GrpObj 𝒢] (Y : Over Z) where
  /-- The total space `P`. -/
  tot : Over Z
  [modObj : ModObj 𝒢 tot]
  /-- The projection `π : P → Y`. -/
  proj : tot ⟶ Y
  smul_proj : ModObj.smul (M := 𝒢) (X := tot) ≫ proj = snd 𝒢 tot ≫ proj
  isIso_act : IsIso (pullback.lift (ModObj.smul (M := 𝒢) (X := tot)) (snd 𝒢 tot) smul_proj)
  flat : Flat proj.left
  surjective : Surjective proj.left
  locallyOfFinitePresentation : LocallyOfFinitePresentation proj.left
attribute [instance] Scheme.Torsor.modObj
variable {X S : Scheme.{u}} (p : X ⟶ S) (𝒢 : Over X) [GrpObj 𝒢]

/-- `Bun_𝒢` over `Sch/S`, for a group scheme `𝒢` over `X → S`: pairs `(T, P)` of an `S`-scheme `T`
and a `𝒢`-torsor `P` over `X ×_S T`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §10.1.5.
Catalogue: rt-def-moduli-stack-g-bundles-4. -/
structure Bun where
  /-- The test scheme `T → S`. -/
  base : Over S
  /-- The family of `𝒢`-torsors on `X ×_S T`. -/
  torsor : Scheme.Torsor 𝒢 ((Over.pullback p).obj base)

namespace Bun
variable {p 𝒢}

/-- A morphism `(T', P') → (T, P)` of `Bun_𝒢`: `f : T' → T` and an equivariant `P' → P` over
`X ×_S f` making the square cartesian (an isomorphism `P' ≅ (X ×_S f)^* P`).
See more: ben-zvi-sakellaridis-venkatesh-relative, §10.1.5.
Catalogue: rt-def-moduli-stack-g-bundles-4. -/
@[ext]
structure Hom (a b : Bun p 𝒢) where
  /-- The map of test schemes. -/
  base : a.base ⟶ b.base
  /-- The map of total spaces. -/
  tot : a.torsor.tot ⟶ b.torsor.tot
  [isModHom : IsModHom 𝒢 tot]
  isPullback : IsPullback tot a.torsor.proj b.torsor.proj ((Over.pullback p).map base)
attribute [instance] Hom.isModHom

/-- `Bun_𝒢` as a category (fibred in groupoids over `Sch/S`).
See more: ben-zvi-sakellaridis-venkatesh-relative, §10.1.5.
Catalogue: rt-def-moduli-stack-g-bundles-4. -/
instance : Category (Bun p 𝒢) where
  Hom := Hom
  id a := { base := 𝟙 _, tot := 𝟙 _
            isPullback := by rw [CategoryTheory.Functor.map_id]; exact IsPullback.id_horiz _ }
  comp f g := { base := f.base ≫ g.base, tot := f.tot ≫ g.tot
                isPullback := by
                  rw [CategoryTheory.Functor.map_comp]
                  exact f.isPullback.paste_horiz g.isPullback }
  id_comp f := Hom.ext (Category.id_comp f.base) (Category.id_comp f.tot)
  comp_id f := Hom.ext (Category.comp_id f.base) (Category.comp_id f.tot)
  assoc f g h := Hom.ext (Category.assoc f.base g.base h.base) (Category.assoc f.tot g.tot h.tot)

/-- The structure functor `Bun_𝒢 → Sch/S`, `(T, P) ↦ T`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §10.1.5.
Catalogue: rt-def-moduli-stack-g-bundles-4. -/
def toBase : Bun p 𝒢 ⥤ Over S where
  obj a := a.base
  map f := Hom.base f

/-- The topology on `Bun_𝒢` inherited from a precoverage `K` of `Sch/S` (Stacks 06NU).
See more: ben-zvi-sakellaridis-venkatesh-relative, §1.1.1, unnumbered.
Catalogue: rt-def-automorphic-sheaf. -/
def topology (K : Precoverage (Over S)) : GrothendieckTopology (Bun p 𝒢) :=
  (K.comap toBase).toGrothendieck

end Bun
attribute [local instance] Over.grpObjMkPullbackSnd

/-- `Bun_G`, for a group scheme `G → S`: `Bun` of the constant group `X ×_S G` over `X`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §10.1.5.
Catalogue: rt-def-moduli-stack-g-bundles-4. -/
abbrev BunG {G : Scheme.{u}} (f : G ⟶ S) [GrpObj (Over.mk f)] : Type (u + 1) :=
  Bun p (Over.mk (pullback.snd f p))

/-- Automorphic sheaves for `G`: sheaves on `Bun_G` with values in `A`, for the topology
inherited from `K` (étale, smooth, …; the sheaf theory is the choice of `K` and `A`).
See more: ben-zvi-sakellaridis-venkatesh-relative, §1.1.1, unnumbered.
Catalogue: rt-def-automorphic-sheaf. -/
abbrev AutomorphicSheaf {G : Scheme.{u}} (f : G ⟶ S) [GrpObj (Over.mk f)]
    (K : Precoverage (Over S)) (A : Type*) [Category A] :=
  Sheaf (Bun.topology (p := p) (𝒢 := Over.mk (pullback.snd f p)) K) A

end AlgebraicGeometry

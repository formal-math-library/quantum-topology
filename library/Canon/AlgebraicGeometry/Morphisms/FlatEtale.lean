import Canon.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Morphisms.Flat

universe u

open CategoryTheory

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- A morphism `f : X ⟶ Y` is flat at `x : X` if the local ring `𝒪_{X,x}` is flat as an
`𝒪_{Y,f(x)}`-module via the stalk map. `f` is flat (Mathlib's `Flat f`) iff it is flat at every
point.
Original citation: Poonen, Rational Points on Varieties, Definition 3.3.3.
See more: Stacks Project, Tag 01U2, Definition 29.25.1; Vistoli, Notes on Grothendieck topologies,
fibered categories and descent theory, arXiv:math/0412512.
Original citation: Milne, Lectures on Étale Cohomology, p. 19.
See more: Stacks Project, Morphisms of Schemes, Definition 29.25.1(1).
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 1.5(1), p. 13.
Catalogue: nt-def-flat-morphism. -/
def Scheme.Hom.FlatAt (f : X ⟶ Y) (x : X) : Prop :=
  (f.stalkMap x).hom.Flat

/-- A morphism `f : X ⟶ Y` is unramified in Milne's sense if it is of finite type (locally of
finite type and quasi-compact) and every stalk map `𝒪_{Y,f(x)} → 𝒪_{X,x}` is an unramified local
homomorphism (`𝔪_Y 𝒪_{X,x} = 𝔪_X`, residue field extension finite and separable).
Original citation: Milne, Lectures on Étale Cohomology, p. 20.
See more: Lenstra, Galois theory for schemes; Stacks Project, Tag 024L.
Catalogue: nt-def-unramified-morphism. -/
class UnramifiedOfFiniteType (f : X ⟶ Y) : Prop
    extends LocallyOfFiniteType f, QuasiCompact f, Unramified f

/-- A morphism `f : X ⟶ Y` is étale in Milne's sense if it is flat and unramified; in particular
it is of finite type. Grothendieck's `Etale` asks only for local finite presentation.
Original citation: Milne, Lectures on Étale Cohomology, §2.4.
See more: Lenstra, Galois theory for schemes, 6.8.
Catalogue: nt-def-tale-morphism-3. -/
class EtaleOfFiniteType (f : X ⟶ Y) : Prop extends Flat f, UnramifiedOfFiniteType f

/-- Let `f : X ⟶ S` be smooth of relative dimension `r` at `x`. Germs `g₁, …, g_r ∈ 𝒪_{X,x}` form
a system of local coordinates at `x` if they extend to sections `s₁, …, s_r` on an open
neighbourhood `U` of `x` such that the `S`-morphism `(s₁, …, s_r) : U → 𝔸^r_S` is étale.
Original citation: Poonen, Rational Points on Varieties, Definition 3.5.49.
See more: Stacks Project, Tag 054L (Lemma 29.36.20).
Catalogue: nt-def-local-coordinates. -/
def Scheme.Hom.IsLocalCoordinateSystemAt (f : X ⟶ Y) (x : X) {r : ℕ}
    (g : Fin r → X.presheaf.stalk x) : Prop :=
  f.SmoothOfRelativeDimensionAt r x ∧
    ∃ (U : X.Opens) (hx : x ∈ U) (s : Fin r → Γ(X, U)),
      (∀ i, X.presheaf.germ U x hx (s i) = g i) ∧
      Etale (AffineSpace.homOfVector (U.ι ≫ f)
        fun i : ULift.{u} (Fin r) ↦ U.topIso.inv (s i.down))

/-- A variety `X₀` over a field `k` (here any `k`-scheme `f : X₀ ⟶ Spec k`) regarded as a scheme
over `Spec ℤ`: its structure morphism composed with `Spec k → Spec ℤ`, induced by `ℤ → k` (for
`k = 𝔽_q` this is `ℤ → ℤ/pℤ ↪ 𝔽_q`). It is of finite type over `ℤ` when `k` is finite.
Original citation: Milne, Lectures on Étale Cohomology, Remark 26.1.
See more: Mustaţă, Zeta functions in algebraic geometry, §6.5.
Catalogue: nt-con-regarding-a-variety-over-fq-as-a-scheme-of-finite-type-over. -/
noncomputable def Scheme.Hom.overSpecInt {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) :
    Over (Spec (.of (ULift.{u} ℤ))) :=
  Over.mk (f ≫ Spec.map (CommRingCat.ofHom ((Int.castRingHom k).comp ULift.ringEquiv.toRingHom)))

end AlgebraicGeometry

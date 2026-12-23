import Canon.AlgebraicGeometry.Perfect.Basic
import Canon.NumberTheory.ArithmeticDuality.CompactSupport
import Canon.AlgebraicGeometry.Group.FiniteFlat.Basic
import Canon.AlgebraicGeometry.Group.Finite
import Canon.RingTheory.Valuation.ValuedField
import Canon.RingTheory.Discriminant.Basic
import Mathlib.RingTheory.Discriminant

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory TensorProduct
open scoped MonObj

noncomputable section

/-- `ord mod p : K×/K×ᵖ → ℤ/p` (multiplicatively), `ord x = -log v(x)` so `ord π = 1` for a
uniformiser; `a(N)` is its value at `α(N)`.
See more: milne-adt, p. 313, prose, after Lemma B.1.
Catalogue: nt-def-invariants-n-and-a-n-of-an-extension-of-z-pz-by-p. -/
def Valuation.kummerOrd {K : Type*} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ)))
    (p : ℕ) :
    Kˣ ⧸ (powMonoidHom p : Kˣ →* Kˣ).range →* Multiplicative (ZMod p) :=
  let f : Kˣ →* Multiplicative (ZMod p) := (AddMonoidHom.toMultiplicative
    (Int.castAddHom (ZMod p))).comp (WithZero.unitsWithZeroEquiv.toMonoidHom.comp
      (Units.map (v : K →* WithZero (Multiplicative ℤ))))⁻¹
  QuotientGroup.lift _ f (by
    rintro _ ⟨y, rfl⟩
    rw [MonoidHom.mem_ker, powMonoidHom_apply, map_pow, ← ofAdd_toAdd (f y), ← ofAdd_nsmul,
      nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero])

/-- The discriminant ideal of `B` of rank `n = finrank R B`, spanned by all `det Tr(b_i b_j)`,
`b` an `n`-tuple; `N = Spec B` has discriminant `discrSpanIdeal R B` and order `finrank R B`.
See more: milne-adt, p. 241, prose (Euler-Poincaré characteristics, before Theorem 1.14).
Catalogue: nt-def-discriminant-of-a-finite-flat-group-scheme. -/
def Algebra.discrSpanIdeal (R B : Type*) [CommRing R] [CommRing B] [Algebra R B] : Ideal R :=
  Ideal.span (Set.range fun b : Fin (Module.finrank R B) → B => Algebra.discr R b)

namespace AlgebraicGeometry.GroupScheme

open Scheme

variable {S : Scheme.{u}}

/-- An embedding of group schemes: a homomorphism that is also a closed immersion.
See more: milne-adt, Appendix A, p. 307, prose (opening definition).
Original citation: Poonen (2017), Rational points on varieties, Definition 5.2.11.
See more: Stacks Project, Definition 39.4.3 and the sentence after it; Gille, Introduction to
reductive group schemes over rings, 4.3.
Catalogue: nt-def-closed-immersion-of-group-schemes. -/
structure IsEmbedding {G H : Over S} [GrpObj G] [GrpObj H] (f : G ⟶ H) : Prop where
  isMonHom : IsMonHom f
  isClosedImmersion : IsClosedImmersion f.left

variable (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)

/-- `F^h_{N/S} : N → N^(p^h)` is zero: its first component `F_N^h` is `π ≫ F_S^h ≫ e`.
See more: milne-adt, p. 225, prose.
Catalogue: nt-def-height-of-a-finite-group-scheme. -/
def IsKilledByFrobenius (N : Over S) [GrpObj N] (h : ℕ) : Prop :=
  let FN : End N.left :=
    N.left.absoluteFrobenius p (by rw [← map_natCast N.hom.appTop.hom, hS, map_zero])
  let FS : End S := S.absoluteFrobenius p hS
  (FN ^ h : End N.left) = N.hom ≫ (FS ^ h : End S) ≫ (η[N] : 𝟙_ _ ⟶ N).left

/-- `N` has height `h`: `F^h_{N/S} = 0` with `h` least (so `F^{h-1} ≠ 0`); the trivial group: `0`.
See more: milne-adt, p. 225, prose.
Catalogue: nt-def-height-of-a-finite-group-scheme. -/
def HasHeight (N : Over S) [GrpObj N] (h : ℕ) : Prop :=
  IsLeast {h' | IsKilledByFrobenius p hS N h'} h

/-- A maximal finite subgroup scheme `N^f ↪ N` (finite flat, of order `order`) containing every
finite subgroup scheme; Milne's `N_v^f` is this for `N ×_U Spec O_v^h`.
See more: milne-adt, §3, p. 255, prose, before Theorem 3.5.
Catalogue: nt-con-maximal-finite-subgroup-scheme-at-a-closed-point-and-its-dis. -/
structure MaximalFiniteSubgroup (G : Over S) [GrpObj G] where
  sub : Over S
  [grpObj : GrpObj sub]
  incl : sub ⟶ G
  isEmbedding : IsEmbedding incl
  order : ℕ
  isFiniteFlatOfOrder : IsFiniteFlatOfOrder sub order
  maximal : ∀ (H : Over S) [GrpObj H] (j : H ⟶ G), IsEmbedding j → IsFinite H.hom →
    ∃ k : H ⟶ sub, k ≫ incl = j

attribute [instance] MaximalFiniteSubgroup.grpObj

/-- The value `ζ ∈ Γ(T, O_T)` of a `T`-point of `μ_n`: the image of `[1] ∈ Γ(S, O_S)[ℤ/n]`.
See more: milne-adt, p. 313, prose, after Lemma B.1.
Catalogue: nt-def-invariants-n-and-a-n-of-an-extension-of-z-pz-by-p. -/
def muPointCoord {n : ℕ} {T : Over S} (ζ : T ⟶ (mu S n).X) : Γ(T.left, ⊤) :=
  (baseChangeHomEquiv (CommRingCat.ofHom (algebraMap Γ(S, ⊤)
    (MonoidAlgebra Γ(S, ⊤) (Multiplicative (ZMod n))))) T ζ).1.hom
    (MonoidAlgebra.of _ _ (Multiplicative.ofAdd 1))

/-- The `T`-point `1 ∈ ℤ/p` of the constant group scheme `(ℤ/p)_S`.
See more: milne-adt, p. 313, prose, after Lemma B.1.
Catalogue: nt-def-invariants-n-and-a-n-of-an-extension-of-z-pz-by-p. -/
def constantOne (T : Over S) : T ⟶ (constant S (Multiplicative (ULift.{u} (ZMod p)))).X :=
  (constantRepresentableBy S _).homEquiv.symm
    (LocallyConstant.const _ (Multiplicative.ofAdd (ULift.up 1)))

section Kummer

variable (K : Type u) [Field K] (p : ℕ) [Fact p.Prime]

/-- An extension `0 → μ_p → N → ℤ/p → 0` over `K` with `α(N) = [alpha] ∈ K×/K×ᵖ`: `μ_p = ker π`
on points, and `π⁻¹(1)` is the Kummer `μ_p`-torsor `{x | xᵖ = alpha}`, `μ_p`-equivariantly and
naturally in `T` (pulling back along `g : T' ⟶ T` is `Γ(g)` on coordinates).
See more: milne-adt, p. 313, prose, after Lemma B.1.
Catalogue: nt-def-invariants-n-and-a-n-of-an-extension-of-z-pz-by-p. -/
structure MuExtension where
  N : CommGrp (Over (Spec (.of K)))
  i : (mu (Spec (.of K)) p).X ⟶ N.X
  π : N.X ⟶ (constant (Spec (.of K)) (Multiplicative (ULift.{u} (ZMod p)))).X
  isEmbedding : IsEmbedding i
  isMonHom_π : IsMonHom π
  ker (T : Over (Spec (.of K))) (x : T ⟶ N.X) : x ≫ π = 1 → ∃! ζ, ζ ≫ i = x
  alpha : Kˣ
  torsor (T : Over (Spec (.of K))) :
    {x : T ⟶ N.X // x ≫ π = constantOne p T} ≃
      {y : Γ(T.left, ⊤) // y ^ p = ((ΓSpecIso (.of K)).inv ≫ T.hom.appTop).hom alpha}
  torsor_smul (T : Over (Spec (.of K))) (ζ : T ⟶ (mu (Spec (.of K)) p).X) (x : T ⟶ N.X) (hx)
    (hx') : (torsor T ⟨ζ ≫ i * x, hx'⟩).1 = muPointCoord ζ * (torsor T ⟨x, hx⟩).1
  torsor_natural {T T' : Over (Spec (.of K))} (g : T' ⟶ T) (x : T ⟶ N.X) (hx) (hx') :
    (torsor T' ⟨g ≫ x, hx'⟩).1 = g.left.appTop.hom (torsor T ⟨x, hx⟩).1

/-- `α(N) ∈ K×/K×ᵖ`, the class of the extension.
See more: milne-adt, p. 313, prose, after Lemma B.1.
Catalogue: nt-def-invariants-n-and-a-n-of-an-extension-of-z-pz-by-p. -/
def MuExtension.alphaClass {K p} [Field K] [Fact p.Prime] (E : MuExtension K p) :
    Kˣ ⧸ (powMonoidHom p : Kˣ →* Kˣ).range :=
  QuotientGroup.mk E.alpha

/-- `a(N) ∈ ℤ/p` (multiplicatively), `ord α(N) mod p` for the valuation `v` of `K`.
See more: milne-adt, p. 313, prose, after Lemma B.1.
Catalogue: nt-def-invariants-n-and-a-n-of-an-extension-of-z-pz-by-p. -/
def MuExtension.aInv {K p} [Field K] [Fact p.Prime] (E : MuExtension K p)
    (v : Valuation K (WithZero (Multiplicative ℤ))) : Multiplicative (ZMod p) :=
  v.kummerOrd p E.alphaClass

end Kummer

/-- The discriminant `d_v^f` of `N^f` over `Spec O`: the discriminant ideal of `Γ(N^f, O)`.
See more: milne-adt, §3, p. 255, prose, before Theorem 3.5.
Catalogue: nt-con-maximal-finite-subgroup-scheme-at-a-closed-point-and-its-dis. -/
def MaximalFiniteSubgroup.discriminant {O : CommRingCat.{u}} {G : Over (Spec O)} [GrpObj G]
    (M : MaximalFiniteSubgroup G) : Ideal O :=
  letI := ((ΓSpecIso O).inv ≫ M.sub.hom.appTop).hom.toAlgebra
  Algebra.discrSpanIdeal O Γ(M.sub.left, ⊤)

end AlgebraicGeometry.GroupScheme

/-- `N` is local-étale: `N` is local (infinitesimal) and its Cartier dual is étale.
See more: milne-adt, p. 272, prose, unnumbered.
Catalogue: nt-def-local-tale-and-local-local-group-schemes. -/
def FiniteCommGroupScheme.IsLocalEtale {k : Type u} [Field k] (N : FiniteCommGroupScheme k) :
    Prop := N.IsOfType false true

/-- `N` is local-local: `N` is local and its Cartier dual is local.
See more: milne-adt, p. 272, prose, unnumbered.
Catalogue: nt-def-local-tale-and-local-local-group-schemes. -/
def FiniteCommGroupScheme.IsLocalLocal {k : Type u} [Field k] (N : FiniteCommGroupScheme k) :
    Prop := N.IsOfType false false

namespace Bialgebra

variable (R B : Type*) [CommRing R] [CommRing B] [Bialgebra R B]

/-- `d : Mor_S(N, G_m) → Mor_S(N², G_m)`, `df(x,y) = f(xy) f(x)⁻¹ f(y)⁻¹`: `Δf (f⊗1)⁻¹ (1⊗f)⁻¹`.
See more: milne-adt, p. 311, prose (before Theorem A.5).
Catalogue: nt-con-mor-s-n-g-m-symmetric-2-cochains-and-the-2-cocycle-group-use. -/
def gmCoboundary₁ : Bˣ →* (B ⊗[R] B)ˣ :=
  Units.map (comulAlgHom R B).toMonoidHom *
    (Units.map (Algebra.TensorProduct.includeLeft : B →ₐ[R] B ⊗[R] B).toMonoidHom)⁻¹ *
    (Units.map (Algebra.TensorProduct.includeRight : B →ₐ[R] B ⊗[R] B).toMonoidHom)⁻¹

/-- `f ↦ f_sym`, `f_sym(x,y) = f(y,x) f(x,y)⁻¹`, on `(B ⊗ B)ˣ`.
See more: milne-adt, p. 311, prose (before Theorem A.5).
Catalogue: nt-con-mor-s-n-g-m-symmetric-2-cochains-and-the-2-cocycle-group-use. -/
def gmSymmetrize : (B ⊗[R] B)ˣ →* (B ⊗[R] B)ˣ :=
  Units.map (Algebra.TensorProduct.comm R B B).toAlgHom.toMonoidHom * (MonoidHom.id _)⁻¹

/-- `d : Mor_S(N², G_m) → Mor_S(N³, G_m)`, `df(x,y,z) = f(y,z) f(xy,z)⁻¹ f(x,yz) f(x,y)⁻¹`.
See more: milne-adt, p. 311, prose (before Theorem A.5).
Catalogue: nt-con-mor-s-n-g-m-symmetric-2-cochains-and-the-2-cocycle-group-use. -/
def gmCoboundary₂ : (B ⊗[R] B)ˣ →* (B ⊗[R] (B ⊗[R] B))ˣ :=
  letI : CommRing (B ⊗[R] (B ⊗[R] B)) := Algebra.TensorProduct.instCommRing
  let a : (B ⊗[R] B) ⊗[R] B →ₐ[R] B ⊗[R] (B ⊗[R] B) :=
    (Algebra.TensorProduct.assoc R R R B B B).toAlgHom
  let u (g : B ⊗[R] B →ₐ[R] B ⊗[R] (B ⊗[R] B)) : (B ⊗[R] B)ˣ →* (B ⊗[R] (B ⊗[R] B))ˣ :=
    Units.map g.toMonoidHom
  u Algebra.TensorProduct.includeRight *
    u (Algebra.TensorProduct.map (AlgHom.id R B) (comulAlgHom R B)) *
    (invMonoidHom : (B ⊗[R] (B ⊗[R] B))ˣ →* (B ⊗[R] (B ⊗[R] B))ˣ).comp
      (u (a.comp (Algebra.TensorProduct.map (comulAlgHom R B) (AlgHom.id R B))) *
        u (a.comp Algebra.TensorProduct.includeLeft))

/-- `Mor_S(N², G_m)_sym`, the kernel of `f ↦ f_sym`.
See more: milne-adt, p. 311, prose (before Theorem A.5).
Catalogue: nt-con-mor-s-n-g-m-symmetric-2-cochains-and-the-2-cocycle-group-use. -/
def gmSymmCochains : Subgroup (B ⊗[R] B)ˣ := (gmSymmetrize R B).ker

/-- `Z²_S(N, G_m)_sym`, the kernel of `d` on `Mor_S(N², G_m)_sym`.
See more: milne-adt, p. 311, prose (before Theorem A.5).
Catalogue: nt-con-mor-s-n-g-m-symmetric-2-cochains-and-the-2-cocycle-group-use. -/
def gmSymmCocycles : Subgroup (B ⊗[R] B)ˣ := gmSymmCochains R B ⊓ (gmCoboundary₂ R B).ker

end Bialgebra

import Canon.AlgebraicGeometry.EllipticCurve.Weierstrass.Universal
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Cohomology of stacks of Weierstrass curves

Let `U i` be finitely many functions of the coefficients of a Weierstrass curve. The affine schemes
of the Weierstrass curves on which `U i` is invertible cover an open part of the stack of Weierstrass
curves. Its cohomology with values in the powers of the line bundle `ω` of invariant differentials is
the Čech cohomology of this covering, since the schemes over which two of the curves are identified
are affine too.

With `U = 1` this is the stack of all Weierstrass curves, and with `U = c₄, Δ` the compactified
moduli stack of elliptic curves.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace WeierstrassCurve

variable {ι : Type} (U : ι → MvPolynomial (Fin 5) ℤ)

/-- A Weierstrass curve over `R` with an index `i` for which the function `U i` of its coefficients is
invertible. -/
@[ext]
structure Charted (R : Type) [CommRing R] where
  /-- The curve. -/
  curve : WeierstrassCurve R
  /-- The index `i`. -/
  chart : ι
  isUnit : IsUnit (classifyingHom curve (U chart))

namespace Charted

variable {U} {R S : Type} [CommRing R] [CommRing S]

/-- The groupoid of Weierstrass curves and changes of variables `C`, from `W` to `C • W`. The indices
play no part in it. -/
instance : Category (Charted U R) where
  Hom X Y := {C : VariableChange R // C • X.curve = Y.curve}
  id X := ⟨1, one_smul _ _⟩
  comp f g := ⟨g.1 * f.1, by rw [mul_smul, f.2, g.2]⟩
  id_comp f := Subtype.ext (mul_one f.1)
  comp_id f := Subtype.ext (one_mul f.1)
  assoc f g h := Subtype.ext (mul_assoc h.1 g.1 f.1).symm

/-- The base change of Weierstrass curves along a ring map. -/
def map (φ : R →+* S) : Charted U R ⥤ Charted U S where
  obj X := ⟨X.curve.map φ, X.chart, by
    have h : classifyingHom (X.curve.map φ) = φ.comp (classifyingHom X.curve) :=
      MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun i => by
        fin_cases i <;> simp [classifyingHom]
    rw [h]
    exact X.isUnit.map φ⟩
  map f := ⟨f.1.map φ, by rw [map_variableChange, f.2]⟩
  map_id _ := Subtype.ext (_root_.map_one (VariableChange.mapHom φ))
  map_comp f g := Subtype.ext (_root_.map_mul (VariableChange.mapHom φ) g.1 f.1)

end Charted

/-- A value in `R` for each ring `R` and each chain `W₀ → W₁ → ⋯ → W_s` of Weierstrass curves over
`R`. -/
abbrev ChainFunction (s : ℕ) : Type 1 :=
  ∀ R : CommRingCat.{0}, ComposableArrows (Charted U R) s → R

/-- The Čech cochains of degree `s`: the functions of chains that commute with base change. -/
def cochains (s : ℕ) : AddSubgroup (ChainFunction U s) where
  carrier := {f | ∀ (R S : CommRingCat.{0}) (φ : R ⟶ S) (x : ComposableArrows (Charted U R) s),
    f S (x ⋙ Charted.map φ.hom) = φ.hom (f R x)}
  zero_mem' _ _ φ _ := (map_zero φ.hom).symm
  add_mem' hf hg _ _ φ x := (congrArg₂ (· + ·) (hf _ _ φ x) (hg _ _ φ x)).trans (map_add φ.hom _ _).symm
  neg_mem' hf _ _ φ x := (congrArg (- ·) (hf _ _ φ x)).trans (map_neg φ.hom _).symm

/-- The coboundary of Čech cochains with values in `ω^{⊗k}`: the alternating sum over the omissions of
a curve `W_j`. A value at the curve `W₁` is carried to `W₀` by the factor `uᵏ`, since a change of
variables multiplies the invariant differential by `u`. -/
def coboundary (k : ℤ) (s : ℕ) : ChainFunction U s →+ ChainFunction U (s + 1) :=
  AddMonoidHom.mk' (fun f R x =>
    ((x.map' 0 1).1.u ^ k : Rˣ) * f R ((nerve (Charted U R)).δ 0 x) +
      ∑ j : Fin (s + 1), (-1) ^ ((j : ℕ) + 1) * f R ((nerve (Charted U R)).δ j.succ x))
    fun _ _ => funext fun _ => funext fun _ => (congrArg₂ (· + ·) (mul_add _ _ _)
      ((Finset.sum_congr rfl fun _ _ => mul_add _ _ _).trans Finset.sum_add_distrib)).trans
        (add_add_add_comm _ _ _ _)

/-- The cocycles of degree `s`. -/
def cocycles (k : ℤ) (s : ℕ) : AddSubgroup (ChainFunction U s) :=
  cochains U s ⊓ (coboundary U k s).ker

/-- The coboundaries of degree `s`. -/
def coboundaries (k : ℤ) : (s : ℕ) → AddSubgroup (ChainFunction U s)
  | 0 => ⊥
  | s + 1 => (cochains U s).map (coboundary U k s)

/-- The cohomology `H^s(M; ω^{⊗k})`, `s ≥ 0`, of the open part `M` of the stack of Weierstrass curves
on which one of the functions `U i` is invertible. -/
def cohomology : ℤ → ℤ → AddCommGrpCat.{1}
  | .ofNat s, k => AddCommGrpCat.of
      (cocycles U k s ⧸ (coboundaries U k s).addSubgroupOf (cocycles U k s))
  | .negSucc _, _ => AddCommGrpCat.of PUnit

end WeierstrassCurve

end

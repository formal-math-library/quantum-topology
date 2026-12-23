import Canon.AlgebraicTopology.Spectrum.Symmetric.Shift
import Canon.Lemmas.ComplementaryLemmas.SymmetricModule.ConeBracket
import Canon.Lemmas.ComplementaryLemmas.SymmetricModule.Free
import Canon.Lemmas.ComplementaryLemmas.SymmetricPairing.NaiveMap

/-!
# Left multiplication by a homotopy class and representatives of Toda brackets

Let `M` be a right module over a symmetric ring spectrum `R` of spaces. A homotopy class `x` of `M`
that comes from a based map gives a homomorphism from a free module to `M`, left multiplication by
`x`, and its mapping cone `M/xR`. For based maps `f`, `g` and `h` a nullhomotopy of `f·g` and one of
`g·h` give a homotopy class of `M`, up to sign an element of a Toda bracket.

## Main definitions

* `ComplementaryLemmas.SymmetricModule.TrueGroup`: the true homotopy groups of a symmetric spectrum.
* `ComplementaryLemmas.SymmetricModule.LeftMultiplication`: left multiplications by a homotopy class.
* `ComplementaryLemmas.SymmetricModule.LeftMultiplication.quotient`: the module `M/xR`.
* `ComplementaryLemmas.SymmetricModule.bracketClass`: the class that two nullhomotopies give.
-/

open CategoryTheory SymmetricRingSpectrum

noncomputable section

universe u

namespace ComplementaryLemmas.SymmetricModule

section TrueGroup

variable {X Y : SymmetricSpectrum.{u}} {k : ℤ}

/-- **The true homotopy group** `π_k X`: the natural transformations from the maps `X → E` into
semistable symmetric spectra `E` to the naive homotopy groups `π̂_k E`.

See more: schwede-symmetric-spectra p.205 -/
def TrueGroup (X : SymmetricSpectrum.{u}) (k : ℤ) : AddCommGrpCat.{u + 1} :=
  .of ({
    carrier := {x | ∀ E F f (g : E.1 ⟶ F.1), x F (f ≫ g) = naiveMap g k (x E f)}
    zero_mem' _ _ _ g := (map_zero (naiveMap g k)).symm
    add_mem' hx hy E F f g := (congrArg₂ (· + ·) (hx E F f g) (hy E F f g)).trans
      (map_add (naiveMap g k) _ _).symm
    neg_mem' hx E F f g := (congrArg Neg.neg (hx E F f g)).trans (map_neg (naiveMap g k) _).symm } :
      AddSubgroup (∀ E : {E : SymmetricSpectrum.{u} // E.IsSemistable}, (X ⟶ E.1) →
        E.1.naiveHomotopyGroup k))

/-- **The comparison homomorphism** `c : π̂_k X → π_k X`. -/
def comparison (X : SymmetricSpectrum.{u}) (k : ℤ) : X.naiveHomotopyGroup k →+ TrueGroup X k where
  toFun x := ⟨fun _ f => naiveMap f k x, fun _ _ f g => naiveMap_comp f g x⟩
  map_zero' := Subtype.ext (funext fun _ => funext fun f => map_zero (naiveMap f k))
  map_add' x y := Subtype.ext (funext fun _ => funext fun f => map_add (naiveMap f k) x y)

/-- **The true homotopy class** `⟨f⟩ ∈ π_k X` of a based map `f : S^{k+n} → X_n`.

See more: schwede-symmetric-spectra p.407 -/
def trueClass {d n : ℕ} (h : (d : ℤ) = k + n) (f : GenLoop (Fin d) (X.X n) (X.base n)) :
    TrueGroup X k :=
  comparison X k (LoopRep.mk n d h f).cls

end TrueGroup

variable {R : SymmetricRingSpectrum.{u}} {M : R.RightModule}

/-- **Left multiplication** by a homotopy class `x ∈ π_k M` of a right module over a symmetric ring
spectrum: a homomorphism `λ_x : F_n S^{k+n} ∧ R → M` that takes the class of the generator
`S^{k+n} → (F_n S^{k+n} ∧ R)_n` to `x`.

See more: standard textbooks
Convention: `π_k M` is the group of natural transformations from the maps of `M` into semistable spectra to their naive homotopy groups; it is isomorphic to the group `π̂_k(QM)` of the source. -/
structure LeftMultiplication (M : R.RightModule) {k : ℤ}
    (x : TrueGroup M.toSymmetricSpectrum k) where
  /-- The level `n`. -/
  n : ℕ
  /-- The dimension `k + n`. -/
  d : ℕ
  d_eq : (d : ℤ) = k + n
  /-- The homomorphism `λ_x`. -/
  hom : freeModule R n d ⟶ M
  trueClass_hom : trueClass (X := M.toSymmetricSpectrum) d_eq (mapLoop hom (freeLoop R n d)) = x

/-- **The module** `M/xR`, the mapping cone of left multiplication by `x`.

See more: standard textbooks -/
def LeftMultiplication.quotient {k : ℤ} {x : TrueGroup M.toSymmetricSpectrum k}
    (l : LeftMultiplication M x) : R.RightModule :=
  moduleCone l.hom

/-- **The class** `⟨(H·S^{j+p}) ∪ (S^{k+n}·H̄)⟩ ∈ π_{1+k+l+j} M` that a nullhomotopy `H` of `f·g`
and a nullhomotopy `H̄` of `g·h` give, for based maps `f : S^{k+n} → M_n`, `g : S^{l+m} → R_m` and
`h : S^{j+p} → R_p`.

See more: standard textbooks
Convention: the cone coordinate of the glued sphere comes first and runs through the cone of `H`, from its tip, and then through that of `H̄`; `R_{m+j}` and `S^{j+n}` in the source are read as `R_{m+p}` and `S^{j+p}`. -/
def bracketClass {k l j : ℤ} {a b c n m p : ℕ} (ha : (a : ℤ) = k + n) (hb : (b : ℤ) = l + m)
    (hc : (c : ℤ) = j + p) {f : GenLoop (Fin a) (M.M n) (M.base n)}
    {g : GenLoop (Fin b) (R.R m) (R.base m)} {h : GenLoop (Fin c) (R.R p) (R.base p)}
    (H : Nullhomotopy (loopProduct M rfl rfl f g))
    (H' : Nullhomotopy (loopProduct R.toRightModule rfl rfl g h)) :
    TrueGroup M.toSymmetricSpectrum (1 + k + l + j) :=
  trueClass (by push_cast; omega) (bracketLoop H H')

end ComplementaryLemmas.SymmetricModule

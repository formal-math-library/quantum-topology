import Mathlib.NumberTheory.Padics.PadicVal.Defs
import Canon.AlgebraicTopology.KTheory.Basic
import Canon.AlgebraicTopology.SteenrodAlgebra.Basic


universe u

open CategoryTheory Opposite TopPair AlgebraicTopology TensorProduct
open scoped LinearAlgebra.Projectivization

namespace RealInfinity

noncomputable def shift : RealInfinity →ₗ[ℝ] RealInfinity :=
  Finsupp.lmapDomain ℝ ℝ Nat.succ

end RealInfinity

structure StableBO where
  space : TopCat.{0}
  stab (n : ℕ) : C(Grassmannian ℝ RealInfinity n, Grassmannian ℝ RealInfinity (n + 1))
  stab_apply (n : ℕ) (X : Grassmannian ℝ RealInfinity n) :
    (stab n X).1 = Submodule.span ℝ {(Finsupp.single 0 1 : RealInfinity)} ⊔
      X.1.map RealInfinity.shift
  incl (n : ℕ) : C(Grassmannian ℝ RealInfinity n, space)
  incl_stab (n : ℕ) (X : Grassmannian ℝ RealInfinity n) : incl (n + 1) (stab n X) = incl n X
  incl_injective (n : ℕ) : Function.Injective (incl n)
  exhaustive (y : space) : ∃ n X, incl n X = y
  isOpen_iff (U : Set space) : IsOpen U ↔ ∀ n, IsOpen (incl n ⁻¹' U)

namespace AlgebraicTopology

noncomputable def uniqueNonzero (M : Type*) [Zero M] : M :=
  open Classical in if h : ∃! x : M, x ≠ 0 then h.exists.choose else 0

noncomputable def dualGenerator {R C M : Type*} [One R] [Zero M] (pair : C → M → R) (u : C) : M :=
  open Classical in if h : ∃! γ : M, pair u γ = 1 then h.exists.choose else 0

end AlgebraicTopology

namespace MultiplicativeCohomologyTheory

noncomputable def cupPow (T : MultiplicativeCohomologyTheory.{u}) (X : TopCat.{u})
    (v : (incl.op ⋙ T.A 1).obj (op X)) : (i : ℕ) → (incl.op ⋙ T.A (i : ℤ)).obj (op X)
  | 0 => T.one X
  | i + 1 => T.mul X (by push_cast; ring) v (cupPow T X v i)

end MultiplicativeCohomologyTheory

namespace Grassmannian

noncomputable def lineHomologyBasis {T : OrdinaryCohomologyWithCup.{0} (ULift.{0} (ZMod 2))}
    (P : KroneckerPairing T) (i : ℕ) :
    (modTwoSingularHomology i).obj (TopCat.of (Grassmannian ℝ RealInfinity 1)) :=
  dualGenerator (fun v γ => P.pair _ i v γ) (T.toMultiplicativeCohomologyTheory.cupPow
    (TopCat.of (Grassmannian ℝ RealInfinity 1)) (uniqueNonzero _) i)

end Grassmannian

namespace StableBO

noncomputable def generator (B : StableBO) (i : ℕ) : (modTwoSingularHomology i).obj B.space :=
  ((modTwoSingularHomology i).map (TopCat.ofHom (B.incl 1))).hom (uniqueNonzero _)

end StableBO

namespace SteenrodAlgebra.DualTwo

noncomputable def primitives {H : Type*} [CommRing H] [Algebra (ZMod 2) H]
    (ψ : H →ₐ[ZMod 2] DualTwo ⊗[ZMod 2] H) : Subalgebra (ZMod 2) H :=
  AlgHom.equalizer ψ Algebra.TensorProduct.includeRight

end SteenrodAlgebra.DualTwo

namespace Projectivization

def realHypersurface (n m : ℕ) (h : m < n) :
    Set (ℙ ℝ (Fin (n + 1) → ℝ) × ℙ ℝ (Fin (m + 1) → ℝ)) :=
  {p | ∑ i : Fin (m + 1), p.1.rep (Fin.castLE (by omega) i) * p.2.rep i = 0}

end Projectivization

noncomputable def unorientedGenerator (i : ℕ) : TopCat.{0} :=
  if Even i then TopCat.of (ℙ ℝ (Fin (i + 1) → ℝ)) else
    let p := padicValNat 2 (i + 1)
    let q := (i + 1) / 2 ^ (p + 1)
    if h : 0 < q then
      TopCat.of (Projectivization.realHypersurface (2 ^ (p + 1) * q) (2 ^ p) (by
        have : 0 < 2 ^ p := by positivity
        rw [pow_succ]; nlinarith))
    else TopCat.of PEmpty

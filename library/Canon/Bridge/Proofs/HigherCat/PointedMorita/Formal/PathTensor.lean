import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.WeakCalculus

/-!
# Inverses of tensor products of paths

The inverse of a tensor product of two paths is the tensor product of their inverses.

## Main results

* `HigherCat.PointedMorita.WeakCalculus.symmPath_tenM`
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita.WeakCalculus

variable {E : WeakCalculus.{u}} {n : ℕ} {f g : E.Mor n}

/-- The inverse of a tensor product of two paths. -/
theorem symmPath_tenM (hf : E.IsPath f) (hg : E.IsPath g) :
    E.symmPath (E.isPath_tenM hf hg) = E.tenM (E.symmPath hf) (E.symmPath hg) := by
  refine cancel_left (E.isPath_tenM hf hg) (h := (src_symmPath _).symm)
    (h' := by rw [E.tgt_tenM, E.src_tenM, src_symmPath, src_symmPath]) ?_
  refine (comp_symmPath _ _).trans (Eq.trans ?_
    (E.tenM_comp f (E.symmPath hf) g (E.symmPath hg) (src_symmPath hf).symm
      (src_symmPath hg).symm))
  rw [comp_symmPath, comp_symmPath, E.src_tenM, E.tenM_one]

end HigherCat.PointedMorita.WeakCalculus

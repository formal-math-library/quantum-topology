import Canon.FactorizationHomology.DiskOperad
import Canon.Lemmas.InfinityCat.CoherentQuasicategory
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.SingularKan

/-!
# The ∞-categories of manifolds and of disks are quasicategories

The mapping objects of the simplicial category of finite families of finitary manifolds are
singular simplicial sets of spaces of morphisms, hence Kan complexes.  So its coherent nerve
`MfldOp n` is a quasicategory, and so is its full simplicial subset `DiskOp n`.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory SSet

namespace FactorizationHomology

namespace MfldOp

variable {n : ℕ}

/-- The mapping objects of the simplicial category of finite families of finitary manifolds
are Kan complexes: they are singular simplicial sets of topological spaces. -/
instance kanComplex_sHom (X Y : MfldOp.Fam.{u} n) : KanComplex (sHom X Y) :=
  TopCat.kanComplex_toSSet_obj (TopCat.of (X ⟶ Y))

/-- The simplicial set `MfldOp n` is a quasicategory: it is the coherent nerve of a simplicial
category whose mapping objects are Kan complexes. -/
instance quasicategory (n : ℕ) : Quasicategory (MfldOp.{u} n) :=
  inferInstanceAs (Quasicategory (SimplicialNerve (MfldOp.Fam.{u} n)))

end MfldOp

/-- The simplicial set `DiskOp n` is a quasicategory: it is a full simplicial subset of the
quasicategory `MfldOp n`. -/
instance quasicategory_diskOp (n : ℕ) : Quasicategory (DiskOp.{u} n : SSet.{u + 1}) :=
  inferInstanceAs (Quasicategory (InfinityCat.fullSubcomplex (MfldOp.{u} n) _ : SSet.{u + 1}))

end FactorizationHomology

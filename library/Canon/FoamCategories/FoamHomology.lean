/-
The homology of foams out of a web into a complex of webs.
-/
import Canon.FoamCategories.BulletHomology

/-!
# Homology of foams out of a web

A complex in the completed category of webs between two objects gives, by the foams of degree
zero of `nFoam•` out of a fixed shifted web, a complex of vector spaces; the homology of these
complexes for all shifts is the bigraded homology of a link diagram.

* `FoamCat.foamHomology`: the bigraded homology of foams out of the identity web.
-/

universe u

noncomputable section

open CategoryTheory CategoryTheory.Bicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The bigraded homology of a complex `K` of webs from `a` to itself: `K` is read in `nFoam•`,
the representable functor of the identity web `q^j 1` of `a` is applied to each term, giving the
`k`-modules of foams of degree zero from `q^j 1`, and the homology is taken in degree `i`.

See more: queffelec-rose-athfraksl-n-foam p.194
Convention: `q^j` is the shift `-j` of `Shifted`; this is the source's functor on the complex that it is given; the source's further step for comparison with Khovanov and Rozansky, the dual, is made in `dualFoamHomology`. -/
def foamHomology {a : NFoam k n} (K : CochainComplex (Idempotents.Karoubi (a ⟶ a)) ℤ) (i j : ℤ) :
    ModuleCat.{u} k :=
  letI : ∀ x y : NFoamBullet k n, Linear k (x ⟶ y) :=
    Shifted.formalSumsHomLinear k (NFoamBulletDiagrams k n) smul_mem_bulletDegree
  letI : Linear k (Idempotents.Karoubi (bulletObj a ⟶ bulletObj a)) := Idempotents.Karoubi.linear k
  ((((linearCoyoneda k (Idempotents.Karoubi (bulletObj a ⟶ bulletObj a))).obj
      (Opposite.op ((toBullet a a).obj (qIdentity a j)))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (((toBullet a a).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)).homology i

end FoamCat

end

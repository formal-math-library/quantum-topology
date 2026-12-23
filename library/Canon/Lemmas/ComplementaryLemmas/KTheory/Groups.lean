/-
The maps of the algebraic K-groups induced by ring homomorphisms.
-/
import Canon.Lemmas.ComplementaryLemmas.KTheory.RingHom
import Canon.Lemmas.HomotopyGroup.SphereSelfMap
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.AlgebraicTopology.SingularSet

/-!
# The K-groups of rings are functors

The `r`-th K-group of a ring is the homotopy group of degree `r + 2` of the second level of its
K-theory spectrum.  A map of spectra keeps the base points of the levels, so it induces
homomorphisms of their homotopy groups; for the map of a ring homomorphism this is the induced map
of the K-groups.

## Main results

All names are in `ComplementaryLemmas.RingKTheory`.

* `levelGroupMap f n r`: the map of homotopy groups of the `n`-th levels of two spectra.
* `groupMap φ r`: the map of the `r`-th K-groups of a ring homomorphism; `groupMap_id`,
  `groupMap_comp`.
* `groupFunctor r`: the functor of the `r`-th K-groups of commutative rings.
-/

open CategoryTheory MonoidalCategory DeltaGeneratedQuillen
open scoped Topology Topology.Homotopy

noncomputable section

namespace ComplementaryLemmas.RingKTheory

section Spectrum

variable {E F G : SSet.SymmetricSpectrum.{0}}

/-- The base point of the realisation of a level of a spectrum. -/
def levelPoint (E : SSet.SymmetricSpectrum.{0}) (n : ℕ) : SSet.toTop.obj (E.X n) :=
  (SSet.toTop.map (CartesianMonoidalCategory.toUnit (SSet.stdSimplex.obj (.mk 0)) ≫
    E.base n)).hom default

/-- A map of spectra keeps the base points. -/
theorem levelMap_levelPoint (f : E ⟶ F) (n : ℕ) :
    (SSet.toTop.map (SSet.SymmetricSpectrum.Hom.app f n)).hom (levelPoint E n) =
      levelPoint F n := by
  have h := SSet.SymmetricSpectrum.Hom.base f n
  rw [levelPoint, levelPoint, ← h, ← Category.assoc, Functor.map_comp _ (_ ≫ _)]
  rfl

/-- **The map of homotopy groups of levels induced by a map of spectra**. -/
def levelGroupMap (f : E ⟶ F) (n r : ℕ) :
    π_ (r + 1) (SSet.toTop.obj (E.X n)) (levelPoint E n) →*
      π_ (r + 1) (SSet.toTop.obj (F.X n)) (levelPoint F n) :=
  MonoidHom.mk' (piMap _ (levelMap_levelPoint f n) (r + 1))
    (piMap_mul _ (levelMap_levelPoint f n) r)

/-- The identity induces the identity. -/
theorem levelGroupMap_id (n r : ℕ) : levelGroupMap (𝟙 E) n r = MonoidHom.id _ := by
  have h : (SSet.toTop.map (SSet.SymmetricSpectrum.Hom.app (𝟙 E) n)).hom =
      ContinuousMap.id (SSet.toTop.obj (E.X n)) := congrArg _ (SSet.toTop.map_id (E.X n))
  refine MonoidHom.ext fun a => ?_
  exact congrFun ((piMap_congr h (levelMap_levelPoint (𝟙 E) n) rfl (r + 1)).trans
    (piMap_id _ rfl (r + 1))) a

/-- A composite induces the composite. -/
theorem levelGroupMap_comp (f : E ⟶ F) (g : F ⟶ G) (n r : ℕ) :
    levelGroupMap (f ≫ g) n r = (levelGroupMap g n r).comp (levelGroupMap f n r) := by
  have h : (SSet.toTop.map (SSet.SymmetricSpectrum.Hom.app (f ≫ g) n)).hom =
      (SSet.toTop.map (SSet.SymmetricSpectrum.Hom.app g n)).hom.comp
        (SSet.toTop.map (SSet.SymmetricSpectrum.Hom.app f n)).hom :=
    congrArg _ (SSet.toTop.map_comp (SSet.SymmetricSpectrum.Hom.app f n)
      (SSet.SymmetricSpectrum.Hom.app g n))
  have h' : (SSet.toTop.map (SSet.SymmetricSpectrum.Hom.app g n)).hom.comp
        (SSet.toTop.map (SSet.SymmetricSpectrum.Hom.app f n)).hom (levelPoint E n) =
      levelPoint G n := h ▸ levelMap_levelPoint (f ≫ g) n
  refine MonoidHom.ext fun a => ?_
  exact congrFun ((piMap_congr h (levelMap_levelPoint (f ≫ g) n) h' (r + 1)).trans
    (piMap_comp _ _ (levelMap_levelPoint f n) (levelMap_levelPoint g n) h' (r + 1)).symm) a

end Spectrum

section Functor

/-- The homotopy group of degree `r + 2` of the `n`-th level of a spectrum. -/
def LevelGroup (E : SSet.SymmetricSpectrum.{0}) (n r : ℕ) : Type :=
  π_ (r + 2) (SSet.toTop.obj (E.X n)) (levelPoint E n)

/-- The homotopy groups of degree at least two of the levels are commutative. -/
instance (E : SSet.SymmetricSpectrum.{0}) (n r : ℕ) : CommGroup (LevelGroup E n r) :=
  inferInstanceAs (CommGroup (HomotopyGroup (Fin (r + 2)) _ _))

variable {R S T : Type} [Ring R] [Ring S] [Ring T] (φ : R →+* S) (ψ : S →+* T)

/-- **The map of the `r`-th K-groups induced by a ring homomorphism**. -/
def groupMap (r : ℕ) :
    LevelGroup (Ring.kTheory R) 2 r →* LevelGroup (Ring.kTheory S) 2 r :=
  levelGroupMap (kTheoryMap φ) 2 (r + 1)

variable (R) in
/-- The identity induces the identity. -/
theorem groupMap_id (r : ℕ) : groupMap (RingHom.id R) r = MonoidHom.id _ := by
  rw [groupMap, kTheoryMap_id, levelGroupMap_id]
  rfl

/-- A composite induces the composite. -/
theorem groupMap_comp (r : ℕ) : groupMap (ψ.comp φ) r = (groupMap ψ r).comp (groupMap φ r) := by
  rw [groupMap, kTheoryMap_comp, levelGroupMap_comp]
  rfl

/-- **The functor of the `r`-th K-groups of commutative rings**: the homotopy groups of degree
`r + 2` of the second levels of the K-theory spectra. -/
def groupFunctor (r : ℕ) : CommRingCat.{0} ⥤ AddCommGrpCat.{0} where
  obj A := AddCommGrpCat.of (Additive (LevelGroup (Ring.kTheory A) 2 r))
  map f := AddCommGrpCat.ofHom (groupMap f.hom r).toAdditive
  map_id A := by
    rw [CommRingCat.hom_id, groupMap_id]
    rfl
  map_comp f g := by
    rw [CommRingCat.hom_comp, groupMap_comp]
    rfl

end Functor

end ComplementaryLemmas.RingKTheory

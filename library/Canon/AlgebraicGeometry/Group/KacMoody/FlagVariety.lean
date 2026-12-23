import Canon.AlgebraicGeometry.Group.KacMoody.Basic
import Canon.DerivedGeometry.ZariskiTopology
import Mathlib.CategoryTheory.Sites.LeftExact

/-!
# The flag variety of a Kac–Moody group

## Main definitions

* `ComplementaryLemmas.kacMoodyFlagVariety G k`: the flag variety `G/B` of a Kac–Moody group over `k`.
* `ComplementaryLemmas.toKacMoodyFlagVariety G k`: the quotient map `G → G/B`.
-/

noncomputable section

universe u

open CategoryTheory KacMoodyRootDatum

namespace ComplementaryLemmas

/-- The functor `A ↦ F(A)/H(A)` of left cosets, for subgroups `H(A)` of `F(A)` that are functorial
in `A`. -/
def groupCosets {C : Type*} [Category C] (F : C ⥤ GrpCat.{u}) (H : ∀ A, Subgroup (F.obj A))
    (hH : ∀ ⦃A A'⦄ (φ : A ⟶ A'), H A ≤ (H A').comap (F.map φ).hom) : C ⥤ Type u where
  obj A := F.obj A ⧸ H A
  map φ := ↾Quotient.map' (F.map φ).hom fun g h hgh ↦ by
    rw [QuotientGroup.leftRel_apply] at hgh ⊢
    rw [← map_inv, ← map_mul]
    exact hH φ hgh
  map_id A := by
    ext x
    induction x using Quotient.inductionOn'
    simp
  map_comp φ ψ := by
    ext x
    induction x using Quotient.inductionOn'
    simp

variable {I X : Type*} [Finite I] [DecidableEq I] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {D : KacMoodyRootDatum I X} (G : IntegralKacMoodyGroup.{u} D)

/-- The Borel subgroups of an integral Kac–Moody group are functorial. -/
theorem borel_le_comap {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    G.borel R ≤ (G.borel S).comap (G.functor.map φ).hom := fun g hg ↦
  (G.mem_borel _).2 fun f hf ↦ by
    rw [G.value_map, RingHom.comp_apply, (G.mem_borel g).1 hg f hf, map_zero]

variable (k : Type u) [CommRing k]

/-- The *flag variety* `G/B` of a Kac–Moody group over `k`, given by its points over `k`-algebras:
it is the sheaf associated with `A ↦ G(A)/B(A)`, where `G` and its Borel subgroup `B` are the base
changes to `k` of an integral Kac–Moody group.

See more: amrw-koszul-tilting p.9
Convention: the quotient is taken in the Zariski topology. In the source `k` is the field of complex numbers. -/
def kacMoodyFlagVariety : Sheaf (DerivedGeometry.zariskiTopology.{u} k) (Type (u + 1)) :=
  (presheafToSheaf _ _).obj (unopUnop _ ⋙
    groupCosets (G.baseChange k) (G.baseChangeBorel k) (fun _ _ _ ↦ borel_le_comap G _) ⋙
      uliftFunctor.{u + 1})

/-- The quotient map `G → G/B` to the flag variety, on points over a `k`-algebra. -/
def toKacMoodyFlagVariety {A : CommAlgCat.{u} k} (g : (G.baseChange k).obj A) :
    (kacMoodyFlagVariety G k).obj.obj (.op (.op A)) :=
  let τ : _ ⟶ (kacMoodyFlagVariety G k).obj := toSheafify _ _
  τ.app _ ⟨QuotientGroup.mk g⟩

end ComplementaryLemmas

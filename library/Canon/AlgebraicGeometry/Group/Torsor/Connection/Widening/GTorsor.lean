import Canon.AlgebraicGeometry.Group.Torsor.Connection
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.ZMod.Defs

universe u

namespace GTorsorWidening

open CategoryTheory AlgebraicGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- The total space `G × X` of the trivial `G`-torsor over `X`. -/
abbrev trivialTot (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (X : CommAlgCat.{u} k ⥤ Type u) :
    CommAlgCat.{u} k ⥤ Type u where
  obj R := G.obj R × X.obj R
  map f := TypeCat.ofHom fun p => ((G.map f).hom p.1, X.map f p.2)
  map_id R := by ext p <;> simp
  map_comp f g := by ext p <;> simp

/-- `G` acts on `G × X` by left multiplication on the first factor. -/
instance trivialTotMulAction (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (X : CommAlgCat.{u} k ⥤ Type u)
    (R : CommAlgCat.{u} k) : MulAction (G.obj R) (G.obj R × X.obj R) where
  smul g p := (g * p.1, p.2)
  one_smul p := Prod.ext (one_mul p.1) rfl
  mul_smul g h p := Prod.ext (mul_assoc g h p.1) rfl

/-- The projection `G × X → X` of the trivial torsor. -/
def trivialProj (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (X : CommAlgCat.{u} k ⥤ Type u) :
    trivialTot G X ⟶ X where
  app R := TypeCat.ofHom Prod.snd
  naturality R S f := by ext; rfl

/-- The trivial torsor `G × X → X` is a `G`-torsor, for every functor `G` to groups and every
prestack `X`: no sheaf condition on `G` enters. -/
theorem isTorsor_trivial (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (X : CommAlgCat.{u} k ⥤ Type u) :
    IsTorsor G (trivialProj G X) where
  map_smul f g e := Prod.ext (map_mul (G.map f).hom g e.1) rfl
  app_smul g e := rfl
  locallyTrivial R x := by
    refine ⟨R, 𝟙 R, ?_, (1, x), ?_, fun S ψ e he => ⟨e.1, ?_, fun g hg => ?_⟩⟩
    · show (algebraMap R R).FaithfullyFlat
      exact RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance
    · show x = X.map (𝟙 R) x
      simp
    · have he' : e.2 = X.map ψ x := by rw [Category.id_comp] at he; exact he
      exact Prod.ext (show e.1 * (G.map ψ).hom 1 = e.1 by simp) he'.symm
    · have h1 := congrArg Prod.fst hg
      change g * (G.map ψ).hom 1 = e.1 at h1
      simpa using h1

/-- The constant presheaf of groups `R ↦ ℤ/2` on `ℚ`-algebras. It is a functor to groups but not
an fpqc sheaf (see `constZ2_not_sheaf`). -/
abbrev constZ2 : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} :=
  (Functor.const _).obj (GrpCat.of (Multiplicative (ZMod 2)))

/-- The point prestack over `ℚ`. -/
abbrev pt : CommAlgCat.{0} ℚ ⥤ Type := (Functor.const _).obj PUnit

/-- Fact (1), the declaration at the instance: the trivial torsor `ℤ/2 × pt → pt` under the
constant presheaf `ℤ/2` is an `IsTorsor`. The torsor is trivial; the group is not (two
elements), and it is the group that lies outside the source. -/
theorem isTorsor_constZ2 : IsTorsor constZ2 (trivialProj constZ2 pt) :=
  isTorsor_trivial constZ2 pt

/-- Fact (2), the dropped assumption negated at the same instance: `constZ2` is not a sheaf.
For the cover of `Spec (ℚ × ℚ)` by its two points (a Zariski cover, so an fpqc cover) a sheaf `G`
(which takes the zero ring to a point) has `G(ℚ × ℚ) → G(ℚ) × G(ℚ)`, restriction along the two
projections, bijective; for `constZ2`
it is the diagonal of `ℤ/2` and misses `(1, the generator)`. -/
theorem constZ2_not_sheaf :
    ¬ Function.Surjective (fun g : constZ2.obj (CommAlgCat.of ℚ (ℚ × ℚ)) =>
      ((constZ2.map (CommAlgCat.ofHom (AlgHom.fst ℚ ℚ ℚ))).hom g,
        (constZ2.map (CommAlgCat.ofHom (AlgHom.snd ℚ ℚ ℚ))).hom g)) := by
  intro h
  obtain ⟨g, hg⟩ := h (1, Multiplicative.ofAdd (1 : ZMod 2))
  have h1 : (g : Multiplicative (ZMod 2)) = 1 := congrArg Prod.fst hg
  have h2 : (g : Multiplicative (ZMod 2)) = Multiplicative.ofAdd (1 : ZMod 2) :=
    congrArg Prod.snd hg
  have h3 : (0 : ZMod 2) = 1 := congrArg Multiplicative.toAdd (h1.symm.trans h2)
  exact absurd h3 (by decide)

end GTorsorWidening

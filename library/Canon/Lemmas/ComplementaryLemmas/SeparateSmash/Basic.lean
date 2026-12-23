import Canon.Lemmas.StableHomotopy.BasedSetModel
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Based spaces as spectra over the zero universe

Over the universe `ℝ⁰` a spectrum is a based space and a map of spectra is a based continuous map.
With the identity monad, all based spaces become the `𝕃`-spectra of a model in which topologies
matter. Its smash product is in `Canon.Lemmas.ComplementaryLemmas.SeparateSmash.Smash`.
-/

open CategoryTheory CategoryTheory.Limits CoordinateFree Opposite Topology

noncomputable section

namespace ComplementaryLemmas.SeparateSmash

open BasedSetModel (R0 univR0 V0 isSpectrum_R0 specHom_ext)

/-- The identity monad on the spectra over `ℝ⁰`. -/
abbrev idMonad : Monad (Spectrum.{0, 0} univR0) := Monad.id _

/-- The based spaces: the spectra over `ℝ⁰`, as algebras over the identity monad. -/
abbrev Space : Type 1 := idMonad.Algebra

/-- The points of a based space. -/
abbrev car (M : Space) : Type := M.A.obj.space V0

/-- The base point. -/
abbrev pt (M : Space) : car M := M.A.obj.base V0

/-- The function of a map of based spaces. -/
def fn {M N : Space} (f : M ⟶ N) : car M → car N := f.f.hom.map V0

/-- The function of a map of based spaces is continuous. -/
theorem continuous_fn {M N : Space} (f : M ⟶ N) : Continuous (fn f) := (f.f.hom.map V0).continuous

/-- The function of an identity map is the identity. -/
@[simp] theorem fn_id (M : Space) (x : car M) : fn (𝟙 M) x = x := rfl

/-- The function of a composite is the composite. -/
@[simp] theorem fn_comp {M N P : Space} (f : M ⟶ N) (g : N ⟶ P) (x : car M) :
    fn (f ≫ g) x = fn g (fn f x) := rfl

/-- A map of based spaces keeps the base point. -/
@[simp] theorem fn_base {M N : Space} (f : M ⟶ N) : fn f (pt M) = pt N := f.f.hom.map_base V0

/-- The structure map of an algebra over the identity monad is the identity. -/
theorem a_eq_id (M : Space) : M.a = 𝟙 M.A := (Category.id_comp _).symm.trans M.unit

/-- Maps of based spaces agree once their functions agree. -/
theorem hom_ext {M N : Space} {f g : M ⟶ N} (h : ∀ x, fn f x = fn g x) : f = g := by
  refine Monad.Algebra.Hom.ext (specHom_ext fun V x => ?_)
  obtain rfl : V = V0 := Subsingleton.elim _ _
  exact h x

/-- Transport from level `V` to level `0`. -/
def tr (M : Space) (V : univR0) (x : M.A.obj.space V) : car M :=
  cast (congrArg M.A.obj.space (Subsingleton.elim V V0)) x

/-- Transport from level `0` to level `V`. -/
def tr' (M : Space) (V : univR0) (x : car M) : M.A.obj.space V :=
  cast (congrArg M.A.obj.space (Subsingleton.elim V0 V)) x

/-- The map of based spaces of a continuous based function. -/
def homMk {M N : Space} (φ : car M → car N) (hc : Continuous φ) (hφ : φ (pt M) = pt N) : M ⟶ N where
  f := ObjectProperty.homMk
    { map := fun V => ⟨fun x => tr' N V (φ (tr M V x)), by
        obtain rfl : V = V0 := Subsingleton.elim _ _
        exact hc⟩
      map_base := fun V => by
        obtain rfl : V = V0 := Subsingleton.elim _ _
        exact hφ
      map_structureMap := fun V W h p => by
        obtain ⟨x, a⟩ := p
        obtain rfl : V = V0 := Subsingleton.elim _ _
        obtain rfl : W = V0 := Subsingleton.elim _ _
        induction a using OnePoint.rec with
        | infty =>
          exact ((congrArg φ (M.A.obj.structureMap_infty _ _ _ x)).trans hφ).trans
            (N.A.obj.structureMap_infty _ _ _ _).symm
        | coe a =>
          rw [Subsingleton.elim a 0]
          exact (congrArg φ (M.A.obj.structureMap_self _ x)).trans
            (N.A.obj.structureMap_self _ _).symm }
  h := by
    rw [a_eq_id, a_eq_id]
    rfl

/-- The function of `homMk φ` is `φ`. -/
@[simp] theorem fn_homMk {M N : Space} (φ : car M → car N) (hc : Continuous φ)
    (hφ : φ (pt M) = pt N) (x : car M) : fn (homMk φ hc hφ) x = φ x := rfl

/-- The constant prespectrum of a based space. -/
abbrev cPre (Z : Type) [TopologicalSpace Z] (z : Z) : Prespectrum.{0, 0} univR0 where
  space _ := Z
  base _ := z
  structureMap _ _ _ := ⟨fun p => p.2.elim z fun _ => p.1, by
    refine continuous_prod_of_discrete_right.2 fun a => ?_
    induction a using OnePoint.rec with
    | infty => exact continuous_const
    | coe a => exact continuous_id⟩
  structureMap_base _ _ _ a := by induction a using OnePoint.rec <;> rfl
  structureMap_infty _ _ _ _ := rfl
  structureMap_self _ _ := rfl
  structureMap_trans _ _ _ _ _ _ _ _ := rfl

/-- The based space `(Z, z)`. -/
abbrev spc (Z : Type) [TopologicalSpace Z] (z : Z) : Space where
  A := ⟨cPre Z z, isSpectrum_R0 _⟩
  a := 𝟙 _
  unit := Category.comp_id _
  assoc := rfl

end ComplementaryLemmas.SeparateSmash

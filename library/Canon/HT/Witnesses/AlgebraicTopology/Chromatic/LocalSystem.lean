import Canon.AlgebraicTopology.Chromatic.LocalSystem
import Canon.AlgebraicTopology.Chromatic.LocalSystem.Sanity
import Mathlib.Algebra.Homology.BifunctorHomotopy
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.Localization
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Localization.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
import Mathlib.Data.ZMod.Basic

open CategoryTheory Limits MonoidalCategory CategoryTheory.Pretriangulated

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Chromatic.LocalSystem

variable (p : ℕ)

/-- Cochain complexes of `𝔽_p`-vector spaces (Mathlib's monoidal structure and shift). -/
abbrev Ch : Type 1 := CochainComplex (ModuleCat.{0} (ZMod p)) ℤ

/-- The quotient functor `Ch(𝔽_p) → K(𝔽_p)`. -/
abbrev Q : Ch p ⥤ HomotopyCategory (ModuleCat.{0} (ZMod p)) (ComplexShape.up ℤ) :=
  HomotopyCategory.quotient _ _

/-- Homotopy equivalences of complexes of `𝔽_p`-vector spaces. -/
abbrev hEq : MorphismProperty (Ch p) := HomologicalComplex.homotopyEquivalences _ _

/-- Left whiskering by a complex preserves homotopies. -/
def whiskerLeftHomotopy (K : Ch p) {L L' : Ch p} {f g : L ⟶ L'} (h : Homotopy f g) :
    Homotopy (K ◁ f) (K ◁ g) :=
  HomologicalComplex.mapBifunctorMapHomotopy₂ (𝟙 K) h _ _

/-- Right whiskering by a complex preserves homotopies. -/
def whiskerRightHomotopy {L L' : Ch p} {f g : L ⟶ L'} (h : Homotopy f g) (K : Ch p) :
    Homotopy (f ▷ K) (g ▷ K) :=
  HomologicalComplex.mapBifunctorMapHomotopy₁ h (𝟙 K) _ _

/-- Homotopy equivalences are stable under tensoring with a complex. -/
instance : (hEq p).IsMonoidal where
  whiskerLeft K _ _ g := by
    rintro ⟨e, rfl⟩
    exact ⟨{ hom := K ◁ e.hom
             inv := K ◁ e.inv
             homotopyHomInvId := (Homotopy.ofEq (whiskerLeft_comp _ _ _).symm).trans
               ((whiskerLeftHomotopy p K e.homotopyHomInvId).trans
                 (Homotopy.ofEq (whiskerLeft_id _ _)))
             homotopyInvHomId := (Homotopy.ofEq (whiskerLeft_comp _ _ _).symm).trans
               ((whiskerLeftHomotopy p K e.homotopyInvHomId).trans
                 (Homotopy.ofEq (whiskerLeft_id _ _))) }, rfl⟩
  whiskerRight _ := by
    rintro ⟨e, rfl⟩ K
    exact ⟨{ hom := e.hom ▷ K
             inv := e.inv ▷ K
             homotopyHomInvId := (Homotopy.ofEq (comp_whiskerRight _ _ _).symm).trans
               ((whiskerRightHomotopy p e.homotopyHomInvId K).trans
                 (Homotopy.ofEq (id_whiskerRight _ _)))
             homotopyInvHomId := (Homotopy.ofEq (comp_whiskerRight _ _ _).symm).trans
               ((whiskerRightHomotopy p e.homotopyInvHomId K).trans
                 (Homotopy.ofEq (id_whiskerRight _ _))) }, rfl⟩

/-- `K(𝔽_p)`, the homotopy category of cochain complexes of `𝔽_p`-vector spaces, with the tensor
product of complexes descended from `Ch(𝔽_p)`, unit `𝔽_p[0]`: the algebraic model of the
homotopy category of `H𝔽_p`-module spectra. -/
abbrev KFp : Type 1 := LocalizedMonoidal (Q p) (hEq p) (Iso.refl ((Q p).obj (𝟙_ (Ch p))))

instance : Preadditive (KFp p) :=
  inferInstanceAs
    (Preadditive (HomotopyCategory (ModuleCat.{0} (ZMod p)) (ComplexShape.up ℤ)))

instance : HasShift (KFp p) ℤ :=
  inferInstanceAs
    (HasShift (HomotopyCategory (ModuleCat.{0} (ZMod p)) (ComplexShape.up ℤ)) ℤ)

/-- Every object of `K(𝔽_p)` is killed by `p`: `p · 𝟙 X = 0`. -/
theorem nsmul_id_eq_zero (X : KFp p) : p • 𝟙 X = 0 := by
  obtain ⟨X, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
  have h : p • 𝟙 X = 0 := by
    ext i x
    change p • x = 0
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
  change p • 𝟙 ((Q p).obj X) = 0
  rw [← (Q p).map_id, ← Functor.map_nsmul, h, Functor.map_zero]

/-- **The fixed-prime convention in `K(𝔽_p)`**: every object of the homotopy category of cochain
complexes of `𝔽_p`-vector spaces (the algebraic model of `H𝔽_p`-module spectra, whose homotopy
groups are `𝔽_p`-vector spaces) is `p`-local, for every prime `p`. -/
instance pLocalConvention [Fact p.Prime] : PLocalConvention (KFp p) p :=
  ChromaticLocalSystemSanity.PLocalConvention.of_nsmul_id_eq_zero p (nsmul_id_eq_zero p)

/-- **The fixed-prime convention at `p = 2`**: every object of `K(𝔽₂)`, the homotopy category of
cochain complexes of `𝔽₂`-vector spaces with the descended tensor product (the algebraic model of
`H𝔽₂`-module spectra), is `2`-local. -/
theorem F : PLocalConvention (KFp 2) 2 :=
  pLocalConvention 2

end HT.Witnesses.AlgebraicTopology.Chromatic.LocalSystem

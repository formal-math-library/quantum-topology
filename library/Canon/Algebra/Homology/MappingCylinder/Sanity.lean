import Canon.Algebra.Homology.MappingCylinder

universe v u

open CategoryTheory Limits Category Opposite

namespace HomologicalComplex

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  {α : Type*} {c : ComplexShape α} [DecidableRel c.Rel]

/-- For `f = 𝟙 K` the mapping cylinder is Mathlib's cylinder of `K`, with `j` the inclusion
`ι₁` at `[1]` and `i` the inclusion `ι₀` at `[0]`. -/
theorem mappingCylinder_id_agreement (K : HomologicalComplex C c) :
    mappingCylinder.ι (𝟙 K) = cylinder.ι₁ K ∧ mappingCylinder.ιTarget (𝟙 K) = cylinder.ι₀ K :=
  ⟨rfl, rfl⟩

/-- `j : X ⟶ Mf` is a degreewise split monomorphism (an r-cofibration), with retraction the
projection onto the `x ⊗ [1]` summand. -/
theorem mappingCylinder.ι_f_comp_sndX_snd {X Y : HomologicalComplex C c} (f : X ⟶ Y) (n : α) :
    (mappingCylinder.ι f).f n ≫ homotopyCofiber.sndX (biprod.lift f (-𝟙 X)) n ≫
      (biprod.snd : Y ⊞ X ⟶ X).f n = 𝟙 (X.X n) := by
  simp [mappingCylinder.ι]

/-- May–Ponto's formulas for `r`: `r ∘ i = id`, `r(x ⊗ [1]) = f x`, `r(x ⊗ [I]) = 0`. -/
theorem mappingCylinder.π_formulas {X Y : HomologicalComplex C c} (f : X ⟶ Y) :
    mappingCylinder.ιTarget f ≫ mappingCylinder.π f = 𝟙 Y ∧
      mappingCylinder.ι f ≫ mappingCylinder.π f = f ∧
      ∀ i j (hij : c.Rel j i),
        homotopyCofiber.inlX (biprod.lift f (-𝟙 X)) i j hij ≫ (mappingCylinder.π f).f j = 0 :=
  ⟨by simp [mappingCylinder.ιTarget, mappingCylinder.π],
    by simp [mappingCylinder.ι, mappingCylinder.π],
    fun i j hij => by simp [mappingCylinder.π]⟩

attribute [local instance] ComplexShape.decidableRelSymm in
/-- The end-point map `ρ = p : Nf ⟶ Y` of the cocylinder factorization is a degreewise split
epimorphism (an r-fibration), split by the inclusion of `Y` at the free end `[1]`. -/
theorem mappingCocylinderFactorization_p_splitEpi {X Y : HomologicalComplex C c} (f : X ⟶ Y)
    (hc : ∀ i, ∃ j, c.Rel i j) (n : α) :
    (homotopyCofiber.sndX (biprod.lift ((opFunctor C c).map f.op) (-𝟙 _)) n ≫
        (biprod.snd : (opFunctor C c).obj (op X) ⊞ (opFunctor C c).obj (op Y) ⟶ _).f n).unop ≫
      (mappingCocylinderFactorization f hc).p.f n = 𝟙 (Y.X n) :=
  congrArg Quiver.Hom.unop (mappingCylinder.ι_f_comp_sndX_snd ((opFunctor C c).map f.op) n)

end General

section ChainComplexes

variable {R : Type u} [Ring R] {X Y : ChainComplex (ModuleCat.{u} R) ℤ} (f : X ⟶ Y)

/-- The mapping cylinder of a map of `R`-chain complexes into a zero complex (the cone on `X`)
is contractible. -/
theorem mappingCylinder_isContractible_of_isZero (hY : IsZero Y) :
    (mappingCylinder f).IsContractible :=
  ⟨(mappingCylinder.homotopyEquiv f fun j => ⟨j + 1, rfl⟩).trans
    (HomotopyEquiv.ofIso hY.isoZero)⟩

/-- The mapping cocylinder of a map of `R`-chain complexes out of a zero complex (the paths in
`Y` starting at `0`) is contractible. -/
theorem mappingCocylinder_isContractible_of_isZero (hX : IsZero X) :
    (mappingCocylinder f).IsContractible :=
  ⟨(mappingCocylinder.homotopyEquiv f fun i => ⟨i - 1, by simp⟩).symm.trans
    (HomotopyEquiv.ofIso hX.isoZero)⟩

end ChainComplexes

end HomologicalComplex

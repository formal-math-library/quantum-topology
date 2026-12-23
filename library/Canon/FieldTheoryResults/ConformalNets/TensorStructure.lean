/-
The symmetric monoidal categories of finite conformal nets, defects and sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalTensor
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TensorCategories.Sectors
import Canon.FieldTheoryResults.ConcreteTwoCategory.SymmetricMonoidal

/-!
# The symmetric monoidal categories of nets, defects and sectors

Tensor products of finite conformal nets, of defects and of sectors make each of the three
categories symmetric monoidal: products of morphisms, associators, unitors and braidings act on the
factors. The tensor products are those constructed in `FieldTheoryResults.ConformalNets.spatialTensor`, unless
others are given.

## Main definitions

* `FieldTheoryResults.ConformalNets.NetTensor`: the structure on finite conformal nets.
* `FieldTheoryResults.ConformalNets.DefectTensor`: the structure on defects.
* `FieldTheoryResults.ConformalNets.SectorTensor`: the structure on sectors.
-/

noncomputable section

namespace FieldTheoryResults.ConformalNets

open ConcreteTwoCategory (SymMonStr smc)

/-- The symmetric monoidal structure on finite conformal nets and their isomorphisms, for the chosen
tensor products `T`: nets are tensored objectwise, by the spatial tensor product of von Neumann
algebras, and the unit is the trivial net.

See more: bdh-conformal-nets-iv p.7
Convention: `T` chooses the tensor products, by default those that `spatialTensor` constructs; any two choices agree by exactly one isomorphism that keeps both factors. Associators, unitors and braidings are the only isomorphisms that keep or exchange the factors. -/
abbrev NetTensor (T : SpatialTensor := spatialTensor) : SymMonStr FiniteNet :=
  ⟨T.monoidalCategory₀, T.symmetricCategory₀⟩

/-- The symmetric monoidal structure on defects and their isomorphisms, for the chosen tensor
products `T`: defects are tensored objectwise, over the tensor products of their nets, and the unit
is the identity defect of the trivial net.

See more: bdh-conformal-nets-iv p.8
Convention: `T` chooses the tensor products, by default those that `spatialTensor` constructs; any two choices agree by exactly one isomorphism that keeps both factors. Associators, unitors and braidings are the only isomorphisms that keep or exchange the factors. -/
abbrev DefectTensor (T : SpatialTensor := spatialTensor) : SymMonStr DefectObj :=
  ⟨T.monoidalCategory₁, T.symmetricCategory₁⟩

/-- The symmetric monoidal structure on sectors, for the chosen tensor products `T`: sectors are
tensored by the tensor product of Hilbert spaces, over the tensor products of their defects, and the
unit is the line.

See more: bdh-conformal-nets-iv p.9
Convention: `T` chooses the tensor products, by default those that `spatialTensor` constructs; any two choices agree by exactly one isomorphism that keeps both factors. Associators, unitors and braidings lie over those of the defects and have the usual values on product vectors. -/
abbrev SectorTensor (T : SpatialTensor := spatialTensor) : SymMonStr SectorObj :=
  ⟨T.monoidalCategory₂, T.symmetricCategory₂⟩

namespace SpatialTensor

variable (T : SpatialTensor)

/-- Finite conformal nets form a monoidal category. -/
abbrev monoidalNet := (NetTensor T).monoidal

/-- It is symmetric. -/
abbrev symmetricNet := (NetTensor T).symmetric

/-- Defects form a monoidal category. -/
abbrev monoidalDefect := (DefectTensor T).monoidal

/-- It is symmetric. -/
abbrev symmetricDefect := (DefectTensor T).symmetric

/-- Sectors form a monoidal category. -/
abbrev monoidalSector := (SectorTensor T).monoidal

/-- It is symmetric. -/
abbrev symmetricSector := (SectorTensor T).symmetric

/-- The symmetric monoidal groupoid of finite conformal nets. -/
abbrev netObj : smc.{1, 0}.Obj := ⟨FiniteNet, NetTensor T⟩

/-- The symmetric monoidal groupoid of defects. -/
abbrev defectObj : smc.{1, 0}.Obj := ⟨DefectObj, DefectTensor T⟩

/-- The symmetric monoidal category of sectors. -/
abbrev sectorObj : smc.{1, 0}.Obj := ⟨SectorObj, SectorTensor T⟩

end SpatialTensor

end FieldTheoryResults.ConformalNets

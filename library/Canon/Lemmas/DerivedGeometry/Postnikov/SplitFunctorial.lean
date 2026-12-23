import Canon.Lemmas.DerivedGeometry.Postnikov.LevelHomology
import Canon.Lemmas.DerivedGeometry.Postnikov.SplitSquareZero

/-!
# Split extensions along maps of algebras and modules

A map of algebras `φ : T → T'` and a `φ`-semilinear map `ψ : N → N'` give a map
`T ⊕ N[j] ⟶ T' ⊕ N'[j]`, compatible with the square-zero squares and their comparisons with the
next extension.

## Main definitions and results

* `DerivedGeometry.shiftNat`: the map.
* `DerivedGeometry.splitCoverNat_splitCoverMap`, `DerivedGeometry.splitBaseNat_splitBaseMap`:
  compatibility with the next extension.
-/

universe u

open CategoryTheory TrivSqZeroExt

noncomputable section

namespace DerivedGeometry

open CommDGAlgCat DGQuotient SquareZeroIdeals

variable {k : Type u} [CommRing k] {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T']
  [Algebra k T'] {N N' : Type u} [AddCommGroup N] [Module k N] [Module T N] [Module Tᵐᵒᵖ N]
  [IsCentralScalar T N] [IsScalarTower k T N] [AddCommGroup N'] [Module k N'] [Module T' N']
  [Module T'ᵐᵒᵖ N'] [IsCentralScalar T' N'] [IsScalarTower k T' N'] (φ : T →ₐ[k] T')
  (ψ : N →+ N') (hψ : ∀ t n, ψ (t • n) = φ t • ψ n) (j : ℤ)

include hψ in
omit [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [Module T'ᵐᵒᵖ N'] [IsCentralScalar T' N'] in
/-- A semilinear map is linear over the ground ring. -/
theorem semilinear_map_smul (c : k) (n : N) : ψ (c • n) = c • ψ n := by
  rw [← algebraMap_smul T c n, hψ, AlgHom.commutes, algebraMap_smul]

/-- The map of trivial extensions. -/
def extensionMap : TrivSqZeroExt T N →ₐ[k] TrivSqZeroExt T' N' :=
  AlgHom.ofLinearMap
    { toFun := fun x => inl (φ x.fst) + inr (ψ x.snd)
      map_add' := fun x y => TrivSqZeroExt.ext (by simp) (by simp)
      map_smul' := fun c x =>
        TrivSqZeroExt.ext (by simp) (by simp [semilinear_map_smul φ ψ hψ]) }
    (TrivSqZeroExt.ext (by simp) (by simp))
    fun x y => TrivSqZeroExt.ext (by simp) (by simp [hψ])

/-- The first coefficient of an image. -/
@[simp]
theorem fst_extensionMap (x : TrivSqZeroExt T N) : (extensionMap φ ψ hψ x).fst = φ x.fst := by
  simp [extensionMap]

/-- The second coefficient of an image. -/
@[simp]
theorem snd_extensionMap (x : TrivSqZeroExt T N) : (extensionMap φ ψ hψ x).snd = ψ x.snd := by
  simp [extensionMap]

/-- The map of split extensions. -/
def shiftNat : squareZeroShift k T N j ⟶ squareZeroShift k T' N' j :=
  ObjectProperty.homMk
    { toAlgHom := extensionMap φ ψ hψ
      map_mem := fun hx =>
        ⟨fun h => (fst_extensionMap φ ψ hψ _).trans ((congrArg φ (hx.1 h)).trans (map_zero φ)),
          fun h => (snd_extensionMap φ ψ hψ _).trans ((congrArg ψ (hx.2 h)).trans (map_zero ψ))⟩
      map_d := fun _ => map_zero (extensionMap φ ψ hψ) }

/-- The map of split extensions keeps the module. -/
theorem map_mem_shiftIdeal (x : (squareZeroShift k T N j).obj.carrier)
    (hx : x ∈ shiftIdeal k T N j) :
    (shiftNat φ ψ hψ j).hom.toAlgHom x ∈ shiftIdeal k T' N' j :=
  mem_shiftIdeal.2 ((fst_extensionMap φ ψ hψ x).trans
    ((congrArg φ (mem_shiftIdeal.1 hx)).trans (map_zero φ)))

/-- The map of covers of the squares. -/
abbrev splitCoverNat : (splitSquareZero k T N j).cover ⟶ (splitSquareZero k T' N' j).cover :=
  coverNat (shiftNat φ ψ hψ j) (map_mem_shiftIdeal φ ψ hψ j)

/-- The map of bases of the squares. -/
abbrev splitBaseNat : (splitSquareZero k T N j).base ⟶ (splitSquareZero k T' N' j).base :=
  baseNat (shiftNat φ ψ hψ j) (map_mem_shiftIdeal φ ψ hψ j) (map_mem_shiftIdeal φ ψ hψ j)

/-- The maps of covers commute with the maps to the next extensions. -/
theorem splitCoverNat_splitCoverMap : splitCoverNat φ ψ hψ j ≫ splitCoverMap k T' N' j =
    splitCoverMap k T N j ≫ shiftNat φ ψ hψ (j + 1) :=
  hom_ext_apply fun c => by
    let a : TrivSqZeroExt T N := ((splitSquareZero k T N j).coverVal c).fst
    let b : TrivSqZeroExt T N := ((splitSquareZero k T N j).coverVal c).snd
    show inl (TrivSqZeroExt.fst (extensionMap φ ψ hψ a)) +
        inr (TrivSqZeroExt.snd (extensionMap φ ψ hψ b)) =
      extensionMap φ ψ hψ (inl a.fst + inr b.snd)
    exact TrivSqZeroExt.ext (by simp) (by simp)

/-- The maps of bases commute with the comparisons with the next extensions. -/
theorem splitBaseNat_splitBaseMap : splitBaseNat φ ψ hψ j ≫ splitBaseMap k T' N' j =
    splitBaseMap k T N j ≫ shiftNat φ ψ hψ (j + 1) := by
  refine DGQuotient.hom_ext ?_
  exact (((toBase_baseNat_assoc _ _ _ _).trans
    (congrArg (coverNat _ _ ≫ ·) (commQuotientMap_desc _ _))).trans
      (splitCoverNat_splitCoverMap φ ψ hψ j)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ shiftNat φ ψ hψ (j + 1))
          (commQuotientMap_desc _ _))).symm

end DerivedGeometry

end

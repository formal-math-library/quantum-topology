import Canon.Lemmas.ClassicalLanglands.Connection.PicZero
import Canon.Lemmas.ClassicalLanglands.Mukai.Translates.TangentInvariant

/-!
# A connected family containing the trivial bundle has its fibres in `Pic⁰`

Let `A` be an abelian variety over an algebraically closed field of characteristic zero and `Y` a
separated scheme with only constant functions, for instance a proper variety. A family of line
bundles on `A` parametrised by `Y` with one trivial member has all its fibres in `Pic⁰`. For
`Y = A` and the family `t_y^*L ⊗ L⁻¹` this is the theorem of the square.

## Main results

* `ClassicalLanglands.hasPicZeroFibres_of_trivial_fibre`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
  TopologicalSpace DerivedGeometry

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {A Y : Over (Spec (CommRingCat.of k))}

/-- A line bundle on the spectrum of a field is trivial. -/
theorem nonempty_iso_unit_spec_field {K : Type u} [Field K] {L : (Spec (CommRingCat.of K)).Modules}
    (hL : L.IsInvertible) :
    Nonempty (L ≅ SheafOfModules.unit (Spec (CommRingCat.of K)).ringCatSheaf) := by
  obtain ⟨U, hU, e, he⟩ := hL.exists_isGenerator (IsLocalRing.closedPoint K)
  obtain rfl : U = ⊤ := top_le_iff.1 fun x _ => by
    rwa [Subsingleton.elim (α := PrimeSpectrum K) x (IsLocalRing.closedPoint K)]
  exact Scheme.Modules.nonempty_iso_unit_of_forall_isGenerator e fun _ =>
    ⟨⊤, trivial, he.res _⟩

variable [GrpObj A] [IsAlgClosed k] [CharZero k] [IsAbelianVariety A] [IsSeparated Y.hom]

/-- **The fibres of a family with a trivial member lie in `Pic⁰`.** -/
theorem hasPicZeroFibres_of_trivial_fibre (hY : Function.Bijective Y.hom.appTop)
    {N : (A ⊗ Y).left.Modules} (hN : N.IsInvertible) (y₀ : 𝟙_ _ ⟶ Y)
    (htriv : Nonempty ((Scheme.Modules.pullback (A ◁ y₀).left).obj N ≅
      SheafOfModules.unit (A ⊗ 𝟙_ _).left.ringCatSheaf)) :
    HasPicZeroFibres N := by
  intro K _ b s
  obtain ⟨φ, rfl⟩ : ∃ φ, Spec.map φ = b := ⟨Spec.preimage b, Spec.map_preimage b⟩
  let : Algebra k K := φ.hom.toAlgebra
  let T := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K))
  let s' : T ⟶ Y := s
  have : A.left.IsSeparated := ⟨by rw [← Limits.terminal.comp_from A.hom]; infer_instance⟩
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  have hY' : Function.Bijective (algebraMap k Γ(Y.left, ⊤)) := by
    change Function.Bijective
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ Y.hom.appLE ⊤ ⊤ le_top)
    rw [show Y.hom.appLE ⊤ ⊤ le_top = Y.hom.appTop from Scheme.Hom.appLE_eq_app _]
    exact hY.comp (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv)
  obtain ⟨E, hE, hs, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤)
    (x := s'.left (IsLocalRing.closedPoint K)) trivial
  have hrange : Set.range s'.left ⊆ Set.range E.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι, Subsingleton.elim (α := PrimeSpectrum K) x (IsLocalRing.closedPoint K)]
    exact hs
  let t : T ⟶ Over.mk (E.ι ≫ Y.hom) := Over.homMk (IsOpenImmersion.lift E.ι s'.left hrange)
    ((congrArg (· ≫ Y.hom) (IsOpenImmersion.lift_fac E.ι s'.left hrange)).trans (Over.w s') |>
      (Category.assoc _ _ _).symm.trans)
  have ht : t ≫ openInclusion E = s' := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  have e : (A ◁ t).left ≫ (A ◁ openInclusion E).left = (A ◁ s').left := by
    rw [← Over.comp_left, ← whiskerLeft_comp, ht]
  let L := (Scheme.Modules.pullback (A ◁ t).left).obj
    ((Scheme.Modules.pullback (A ◁ openInclusion E).left).obj N)
  have hL : L.IsInvertible := (hN.pullback _).pullback _
  exact (isPicZero_of_isTangentInvariant hL
    ((isTangentInvariant_whiskerLeft hY' hN y₀ htriv hE).pullback t)
    (nonempty_iso_unit_spec_field (hL.pullback _))).of_iso
      ((Scheme.Modules.pullbackComp _ _).app N ≪≫ (Scheme.Modules.pullbackCongr e).app N)

end ClassicalLanglands

end

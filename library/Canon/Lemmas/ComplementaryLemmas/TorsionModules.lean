import Canon.RepresentationTheory.GeometricLanglands.SpectralDecomposition
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Support

/-!
# Modules whose support misses the generic point

Over a domain these are the torsion modules. Their inclusion into all modules has a right adjoint,
the torsion submodule. If the domain is not a field it has no left adjoint.
-/

universe u

noncomputable section

open CategoryTheory GeometricLanglands

open scoped nonZeroDivisors

namespace ComplementaryLemmas

variable (R : Type u) [CommRing R] [IsDomain R]

/-- The modules whose support does not contain the generic point of the spectrum. -/
abbrev torsionModules : ObjectProperty (ModuleCat.{u} R) :=
  nilpotentSheaves (fun M : ModuleCat.{u} R => Module.support R M) {⊥}ᶜ

variable {R}

/-- The support of a module over a domain misses the generic point if and only if the module is
torsion. -/
theorem torsionModules_iff (M : ModuleCat.{u} R) :
    torsionModules R M ↔ ∀ x : M, ∃ r : R, r ≠ 0 ∧ r • x = 0 := by
  rw [torsionModules, nilpotentSheaves, Set.subset_compl_singleton_iff, Module.notMem_support_iff']
  rfl

/-- The torsion submodule of a module, as an object of the category of torsion modules. -/
def torsionPart (M : ModuleCat.{u} R) : (torsionModules R).FullSubcategory :=
  ⟨ModuleCat.of R (Submodule.torsion R M), (torsionModules_iff _).mpr fun x => by
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff (x : M)).mp x.2
    exact ⟨a, nonZeroDivisors.ne_zero a.2, Subtype.ext ha⟩⟩

/-- Maps from a torsion module to `M` are maps to the torsion submodule of `M`. -/
def homTorsionPartEquiv (T : (torsionModules R).FullSubcategory) (M : ModuleCat.{u} R) :
    ((torsionModules R).ι.obj T ⟶ M) ≃ (T ⟶ torsionPart M) where
  toFun f := ⟨ModuleCat.ofHom (f.hom.codRestrict _ fun x => by
    obtain ⟨r, hr, hx⟩ := (torsionModules_iff _).mp T.property x
    exact (Submodule.mem_torsion_iff _).mpr ⟨⟨r, mem_nonZeroDivisors_of_ne_zero hr⟩, by
      rw [Submonoid.mk_smul, ← map_smul, hx, map_zero]⟩)⟩
  invFun g := g.hom ≫ ModuleCat.ofHom (Submodule.torsion R M).subtype
  left_inv _ := rfl
  right_inv _ := rfl

/-- The torsion submodule is right adjoint to the inclusion of the torsion modules. -/
instance isLeftAdjoint_torsionModules_ι : (torsionModules R).ι.IsLeftAdjoint :=
  (Adjunction.adjunctionOfEquivRight homTorsionPartEquiv fun _ _ _ _ _ => rfl).isLeftAdjoint

/-- Over a domain that is not a field the inclusion of the torsion modules has no left adjoint: a
left adjoint would send the ring to a module with an element `u` that maps to every element of every
torsion module, so one non-zero scalar would kill them all. -/
theorem not_isRightAdjoint_torsionModules_ι (hR : ¬ IsField R) :
    ¬ (torsionModules R).ι.IsRightAdjoint := by
  intro h
  let adj := Adjunction.ofIsRightAdjoint (torsionModules R).ι
  let L := (torsionModules R).ι.leftAdjoint.obj (ModuleCat.of R R)
  let u : ModuleCat.of R R ⟶ L.obj := adj.unit.app (ModuleCat.of R R)
  obtain ⟨r, hr, hu⟩ := (torsionModules_iff _).mp L.property (u.hom (1 : R))
  obtain ⟨a, ha, hau⟩ := Ring.exists_not_isUnit_of_not_isField hR
  let T : (torsionModules R).FullSubcategory :=
    ⟨ModuleCat.of R (R ⧸ Ideal.span {r * a}), (torsionModules_iff _).mpr fun x => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact ⟨r * a, mul_ne_zero hr ha, Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mul_mem_right x _ (Ideal.mem_span_singleton_self _))⟩⟩
  let f : ModuleCat.of R R ⟶ (torsionModules R).ι.obj T :=
    ModuleCat.ofHom (Ideal.span {r * a}).mkQ
  have hf : f = u ≫ (torsionModules R).ι.map ((adj.homEquiv _ _).symm f) := by
    rw [← adj.homEquiv_unit, Equiv.apply_symm_apply]
  have hrf : r • f.hom (1 : R) = 0 := by
    rw [hf, ModuleCat.hom_comp, LinearMap.comp_apply, ← map_smul]
    exact (congrArg _ hu).trans (map_zero _)
  have hmem : r ∈ Ideal.span {r * a} := Ideal.Quotient.eq_zero_iff_mem.mp <|
    (congrArg (Ideal.Quotient.mk (Ideal.span {r * a})) (mul_one r)).symm.trans hrf
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hmem
  exact hau (IsUnit.of_mul_eq_one b (mul_left_cancel₀ hr (by rw [mul_one, ← mul_assoc, ← hb])))

end ComplementaryLemmas

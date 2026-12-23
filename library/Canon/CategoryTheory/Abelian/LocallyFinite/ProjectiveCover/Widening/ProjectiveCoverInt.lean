import Canon.CategoryTheory.Abelian.LocallyFinite.ProjectiveCover
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Subobject
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.PrincipalIdealDomain

namespace CategoryTheory.ProjectiveCoverWidening

open Limits

/-- `ℤ` is not an object of finite length in `ModuleCat ℤ`: its subobjects, which are the ideals
of `ℤ`, do not satisfy the descending chain condition. -/
theorem not_isFiniteLengthObject_int : ¬ IsFiniteLengthObject (ModuleCat.of ℤ ℤ) := fun h => by
  have := h.isArtinianObject
  have hw : WellFoundedLT (Subobject (ModuleCat.of ℤ ℤ)) := inferInstance
  have : IsArtinianRing ℤ :=
    (ModuleCat.subobjectModule (ModuleCat.of ℤ ℤ)).symm.toOrderEmbedding.wellFoundedLT
  exact Int.not_isField (IsArtinianRing.isField_of_isDomain ℤ)

/-- The reduction `ℤ ↠ ℤ/2` is a projective cover of `ℤ/2` in EGNO's universal sense in
`ModuleCat ℤ`, a category in which `ℤ` is not of finite length. -/
theorem isUniversalProjectiveCover_int_zmod_two :
    IsUniversalProjectiveCover (ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap :
      ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ZMod 2)) := by
  let p : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ZMod 2) :=
    ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap
  have hP : Projective (ModuleCat.of ℤ ℤ) :=
    ModuleCat.projective_of_free (Module.Basis.singleton Unit ℤ)
  have hp : Epi p := (ModuleCat.epi_iff_surjective p).mpr fun (z : ZMod 2) => by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective (n := 2) z
    exact ⟨n, rfl⟩
  refine ⟨hP, hp, fun {Q} g _ hg => ?_⟩
  have hfac : Projective.factorThru g p ≫ p = g := Projective.factorThru_comp g p
  have hval : ∀ q, (((Projective.factorThru g p).hom q : ℤ) : ZMod 2) = g.hom q := fun q =>
    congrArg (fun k => k.hom q) hfac
  obtain ⟨d, hdiv, q0, hq0⟩ : ∃ d : ℤ, (∀ q, d ∣ (Projective.factorThru g p).hom q) ∧
      ∃ q0, (Projective.factorThru g p).hom q0 = d := by
    let I : Submodule ℤ ℤ := LinearMap.range (Projective.factorThru g p).hom
    refine ⟨Submodule.IsPrincipal.generator I, fun q => ?_,
      LinearMap.mem_range.mp (Submodule.IsPrincipal.generator_mem I)⟩
    obtain ⟨s, hs⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mp
      (LinearMap.mem_range_self (Projective.factorThru g p).hom q)
    exact ⟨s, by rw [hs, smul_eq_mul, mul_comm]⟩
  have hcases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  obtain ⟨q1, hq1⟩ := (ModuleCat.epi_iff_surjective g).mp hg 1
  have hd : (d : ZMod 2) = 1 := by
    obtain ⟨c, hc⟩ := hdiv q1
    have e : (((Projective.factorThru g p).hom q1 : ℤ) : ZMod 2) = 1 := (hval q1).trans hq1
    rw [hc, Int.cast_mul] at e
    rcases hcases (d : ZMod 2) with h | h
    · rw [h, zero_mul] at e
      exact absurd e (by decide)
    · exact h
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero] at hd
    exact absurd hd (by decide)
  let h1 : Q →ₗ[ℤ] ℤ :=
    { toFun := fun q => ((Projective.factorThru g p).hom q : ℤ) / d
      map_add' := fun a b => by
        rw [map_add]
        exact Int.add_ediv_of_dvd_left (hdiv a)
      map_smul' := fun r q => by
        rw [(Projective.factorThru g p).hom.map_smul r q]
        change r * ((Projective.factorThru g p).hom q : ℤ) / d =
          r * (((Projective.factorThru g p).hom q : ℤ) / d)
        exact Int.mul_ediv_assoc r (hdiv q) }
  have h11 : h1 q0 = 1 := by
    change ((Projective.factorThru g p).hom q0 : ℤ) / d = 1
    rw [hq0, Int.ediv_self hd0]
  refine ⟨ModuleCat.ofHom h1, (ModuleCat.epi_iff_surjective _).mpr fun (n : ℤ) => ?_, ?_⟩
  · refine ⟨_, (h1.map_smul n q0).trans ?_⟩
    rw [h11]
    change n * 1 = n
    exact mul_one n
  · ext q
    show (((((Projective.factorThru g p).hom q : ℤ) / d : ℤ)) : ZMod 2) = g.hom q
    rw [← hval q]
    conv_rhs => rw [← Int.mul_ediv_cancel' (hdiv q)]
    rw [Int.cast_mul, hd, one_mul]

/-- The kernel `2ℤ` of `ℤ ↠ ℤ/2` is not superfluous: multiplication by `3` on `ℤ` is not an
epimorphism, though its composite with the reduction is. So the reduction is not a projective
cover in the essential-epimorphism sense. -/
theorem not_superfluous_kernel_int_zmod_two :
    Epi (ModuleCat.ofHom ((3 : ℤ) • LinearMap.id) ≫
        (ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap :
          ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ZMod 2))) ∧
      ¬ Epi (ModuleCat.ofHom ((3 : ℤ) • LinearMap.id) : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) := by
  have hcases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  refine ⟨(ModuleCat.epi_iff_surjective _).mpr fun (z : ZMod 2) => ?_, fun h => ?_⟩
  · rcases hcases z with rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
  · obtain ⟨n, hn⟩ := (ModuleCat.epi_iff_surjective _).mp h (1 : ℤ)
    have e : (3 : ℤ) * n = 1 := hn
    omega

/-- The witness and the failed assumption at one instance: `ℤ ↠ ℤ/2` is a projective cover in
EGNO's universal sense in `ModuleCat ℤ`, and its source `ℤ` is not of finite length. -/
theorem isUniversalProjectiveCover_int_zmod_two_outside :
    IsUniversalProjectiveCover (ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap :
        ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ZMod 2)) ∧
      ¬ IsFiniteLengthObject (ModuleCat.of ℤ ℤ) :=
  ⟨isUniversalProjectiveCover_int_zmod_two, not_isFiniteLengthObject_int⟩

end CategoryTheory.ProjectiveCoverWidening

/-
The homology of a two-step complex after the contraction of its second step.
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Homology after a contraction

A complex made of a space without differential that is mapped into a complex contracted onto a
space of classes has, up to the dimensions, the homology of the induced map to the classes.

## Main definitions

* `BorderedFloer.CurvePairing.homology`: cycles modulo boundaries of an endomorphism.

## Main statements

* `BorderedFloer.CurvePairing.finrank_homology_add`: the dimension of the homology.
-/

namespace BorderedFloer.CurvePairing

open LinearMap

variable {K : Type*} [Field K]

/-- The cycles of an endomorphism modulo the boundaries among them. -/
abbrev homology {V : Type*} [AddCommGroup V] [Module K V] (d : V →ₗ[K] V) : Type _ :=
  ker d ⧸ (range d).submoduleOf (ker d)

/-- Conjugate endomorphisms have homology of one dimension. -/
theorem finrank_homology_congr {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (e : V ≃ₗ[K] W) (d : V →ₗ[K] V) (d' : W →ₗ[K] W)
    (h : ∀ v, e (d v) = d' (e v)) :
    Module.finrank K (homology d) = Module.finrank K (homology d') := by
  have hk : (ker d).map (e : V →ₗ[K] W) = ker d' := by
    ext w
    simp only [Submodule.mem_map, mem_ker, LinearEquiv.coe_coe]
    refine ⟨?_, fun hw => ⟨e.symm w, ?_, e.apply_symm_apply w⟩⟩
    · rintro ⟨v, hv, rfl⟩
      rw [← h, hv, map_zero]
    · exact e.injective (by rw [h, e.apply_symm_apply, hw, map_zero])
  let ek : ker d ≃ₗ[K] ker d' := (e.submoduleMap (ker d)).trans (LinearEquiv.ofEq _ _ hk)
  refine (Submodule.Quotient.equiv _ _ ek ?_).finrank_eq
  ext w
  simp only [Submodule.mem_map, Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype,
    mem_range, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨v, ⟨x, hx⟩, rfl⟩
    exact ⟨e x, by rw [← h, hx]; rfl⟩
  · rintro ⟨y, hy⟩
    refine ⟨ek.symm w, ⟨e.symm y, e.injective ?_⟩, ek.apply_symm_apply w⟩
    rw [h, e.apply_symm_apply, hy]
    exact congrArg Subtype.val (ek.apply_symm_apply w).symm

variable {D S H : Type*} [AddCommGroup D] [Module K D] [AddCommGroup S] [Module K S]
  [AddCommGroup H] [Module K H]

/-- The differential of a two-step complex. -/
def coneMap (c : D →ₗ[K] S) (dS : S →ₗ[K] S) : D × S →ₗ[K] D × S :=
  (inr K D S).comp (c.coprod dS)

variable [FiniteDimensional K D] [FiniteDimensional K S]

/-- The dimension of the homology of a two-step complex whose second step is contracted onto the
classes by `π`, `ι` and `h`. -/
theorem finrank_homology_add (c : D →ₗ[K] S) (dS h : S →ₗ[K] S) (π : S →ₗ[K] H)
    (ι : H →ₗ[K] S) (hdd : dS.comp dS = 0) (hdc : dS.comp c = 0) (hπd : π.comp dS = 0)
    (hdι : dS.comp ι = 0) (hπι : π.comp ι = LinearMap.id)
    (hh : dS.comp h + h.comp dS = LinearMap.id - ι.comp π) :
    Module.finrank K (homology (coneMap c dS)) + Module.finrank K D =
      Module.finrank K H + 2 * Module.finrank K (ker (π.comp c)) := by
  set d := coneMap c dS
  have hzero : ∀ z, dS (c.coprod dS z) = 0 := fun z => by
    simp only [coprod_apply, map_add]
    rw [show dS (c z.1) = 0 from congrFun (congrArg DFunLike.coe hdc) z.1,
      show dS (dS z.2) = 0 from congrFun (congrArg DFunLike.coe hdd) z.2, add_zero]
  have hdd' : range d ≤ ker d := by
    rintro _ ⟨z, rfl⟩
    simp only [mem_ker, d, coneMap, comp_apply, inr_apply, coprod_apply, map_zero, zero_add]
    rw [show dS (c z.1 + dS z.2) = 0 by simpa using hzero z]
    rfl
  have hrange : Module.finrank K (range d) = Module.finrank K (range (c.coprod dS)) := by
    rw [show range d = (range (c.coprod dS)).map (inr K D S) from range_comp _ _]
    exact ((Submodule.equivMapOfInjective _ inr_injective _).finrank_eq).symm
  have hhom : Module.finrank K (homology d) + Module.finrank K (range d) =
      Module.finrank K (ker d) := by
    rw [← (Submodule.submoduleOfEquivOfLe hdd').finrank_eq]
    exact Submodule.finrank_quotient_add_finrank _
  have hker := finrank_range_add_finrank_ker d
  rw [Module.finrank_prod] at hker
  -- a cycle of the second step with no class is a boundary
  have hcyc : ∀ s, dS s = 0 → π s = 0 → s ∈ range dS := fun s h₁ h₂ => by
    have := congrFun (congrArg DFunLike.coe hh) s
    simp only [add_apply, comp_apply, h₁, map_zero, add_zero, sub_apply, id_apply, h₂,
      sub_zero] at this
    exact ⟨h s, this⟩
  have hsub : range (c.coprod dS) ≤ ker dS := by
    rintro _ ⟨z, rfl⟩
    exact mem_ker.2 (hzero z)
  have hsplit : ∀ W : Submodule K S, range dS ≤ W → W ≤ ker dS →
      Module.finrank K W = Module.finrank K (range dS) + Module.finrank K (W.map π) := by
    intro W h₁ h₂
    have key := finrank_range_add_finrank_ker (π.domRestrict W)
    rw [show range (π.domRestrict W) = W.map π by
      rw [domRestrict, range_comp, Submodule.range_subtype]] at key
    have hk : ker (π.domRestrict W) = (range dS).submoduleOf W := by
      ext ⟨s, hs⟩
      simp only [mem_ker, domRestrict_apply, Submodule.submoduleOf, Submodule.mem_comap,
        Submodule.coe_subtype]
      refine ⟨hcyc s (mem_ker.1 (h₂ hs)), ?_⟩
      rintro ⟨x, rfl⟩
      exact congrFun (congrArg DFunLike.coe hπd) x
    rw [hk, (Submodule.submoduleOfEquivOfLe h₁).finrank_eq] at key
    omega
  have h₁ := hsplit (range (c.coprod dS)) (by rw [range_coprod]; exact le_sup_right) hsub
  have hmap : (range (c.coprod dS)).map π = range (π.comp c) := by
    rw [← range_comp, comp_coprod, hπd, range_coprod, range_zero, sup_bot_eq]
  rw [hmap] at h₁
  have h₂ := hsplit (ker dS) (by
    rintro _ ⟨x, rfl⟩
    exact mem_ker.2 (congrFun (congrArg DFunLike.coe hdd) x)) le_rfl
  have htop : (ker dS).map π = ⊤ := by
    refine top_le_iff.1 fun u _ => ⟨ι u, ?_, ?_⟩
    · exact congrFun (congrArg DFunLike.coe hdι) u
    · exact congrFun (congrArg DFunLike.coe hπι) u
  rw [htop, finrank_top] at h₂
  have hkerS := finrank_range_add_finrank_ker dS
  have hkerc := finrank_range_add_finrank_ker (π.comp c)
  omega

end BorderedFloer.CurvePairing

import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.TensorProduct
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Canon.CategoryTheory.Monoidal.Fusion.BrauerPicard.Bimodule

namespace AddSubgroup

variable {A : Type*} [AddCommGroup A] (H₁ H₂ : AddSubgroup A) {T : Type*} [AddCommGroup T]
  (ψ₁ : H₁ →+ H₁ →+ T) (ψ₂ : H₂ →+ H₂ →+ T)

/-- Not the library's main version. `(H₁ ∩ H₂)^⊥ ⊂ H₁ ⊕ H₂`: orthogonal under `ψ₁ × ψ₂` to the antidiagonal
`{(-h, h)}`, which is the kernel of `(h₁, h₂) ↦ h₁ + h₂`. It is defined as the kernel of the map
sending `(h₁, h₂)` to the family `d ↦ ψ₁ d.1 h₁ + ψ₂ d.2 h₂`, `d` ranging over that kernel. -/
def antidiagonalOrthogonalOld : AddSubgroup (H₁ × H₂) :=
  (AddMonoidHom.pi fun d : (H₁.subtype.coprod H₂.subtype).ker =>
    (ψ₁.flip d.1.1).comp (AddMonoidHom.fst H₁ H₂) +
      (ψ₂.flip d.1.2).comp (AddMonoidHom.snd H₁ H₂)).ker

/-- Not the library's main version. The merged subgroup `H ⊂ H₁ + H₂`: the image of `(H₁ ∩ H₂)^⊥` under
`(h₁, h₂) ↦ h₁ + h₂`. -/
def mergedSubgroupOld : AddSubgroup A :=
  (antidiagonalOrthogonalOld H₁ H₂ ψ₁ ψ₂).map (H₁.subtype.coprod H₂.subtype)

/-- Not the library's main version. The descended bicharacter `ψ` on `H`: `(ψ₁ × ψ₂)` of chosen lifts in
`(H₁ ∩ H₂)^⊥` (independence of the lifts is the source's claim). -/
noncomputable def mergedBicharacterOld (x y : mergedSubgroupOld H₁ H₂ ψ₁ ψ₂) : T :=
  ψ₁ (mem_map.1 x.2).choose.1 (mem_map.1 y.2).choose.1 +
    ψ₂ (mem_map.1 x.2).choose.2 (mem_map.1 y.2).choose.2

end AddSubgroup

namespace BrauerPicardBimoduleVariantChecks

/-- As it stood:
The whole of `(ZMod 3)²`. -/
abbrev T3 : AddSubgroup (ZMod 3 × ZMod 3) := ⊤

/-- As it stood:
The symplectic form `ad - bc` on `(ZMod 3)²`. -/
def symp : T3 →+ T3 →+ ZMod 3 :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => x.1.1 * y.1.2 - x.1.2 * y.1.1)
    (fun a b => by simp only [AddSubgroup.coe_add, Prod.fst_add, Prod.snd_add]; ring))
    (fun a b => by
      ext y
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, AddSubgroup.coe_add,
        Prod.fst_add, Prod.snd_add]
      ring)

/-- As it stood:
For `H₁ = H₂ = (ZMod 3)²` with the nondegenerate symplectic form, `(H₁ ∩ H₂)^⊥` is the
diagonal and `H` is everything; `(1, 0) = (2, 0) + (2, 0)`. -/
theorem mem_mergedSubgroup_symp_old : ((1, 0) : ZMod 3 × ZMod 3) ∈
    AddSubgroup.mergedSubgroupOld T3 T3 symp symp := by
  refine AddSubgroup.mem_map.2
    ⟨(⟨(2, 0), AddSubgroup.mem_top _⟩, ⟨(2, 0), AddSubgroup.mem_top _⟩), ?_, ?_⟩
  · refine AddMonoidHom.mem_ker.2 (funext fun d => ?_)
    have hd : d.1.1 + d.1.2 = 0 := Subtype.ext (AddMonoidHom.mem_ker.1 d.2)
    show symp ⟨(2, 0), AddSubgroup.mem_top _⟩ d.1.1 +
      symp ⟨(2, 0), AddSubgroup.mem_top _⟩ d.1.2 = 0
    rw [← map_add, hd, map_zero]
  · rfl

/-- Characterisation (easiest instance): for `H₂ = 0`, `ψ₂ = 0` the lifts are unique and the
descended bicharacter is `ψ₁`. Catalogue: rt-con-merged-subgroup-bicharacter-attached-pair. -/
theorem mergedBicharacter_bot_old {A T : Type*} [AddCommGroup A] [AddCommGroup T]
    (H₁ : AddSubgroup A) (ψ₁ : H₁ →+ H₁ →+ T) (x y : AddSubgroup.mergedSubgroupOld H₁ ⊥ ψ₁ 0)
    (hx : (x : A) ∈ H₁) (hy : (y : A) ∈ H₁) :
    AddSubgroup.mergedBicharacterOld H₁ ⊥ ψ₁ 0 x y = ψ₁ ⟨x, hx⟩ ⟨y, hy⟩ := by
  have lift : ∀ z : AddSubgroup.mergedSubgroupOld H₁ ⊥ ψ₁ 0,
      ((AddSubgroup.mem_map.1 z.2).choose.1 : A) = z := by
    intro z
    have h2 := AddSubgroup.mem_bot.1 (AddSubgroup.mem_map.1 z.2).choose.2.2
    have hs := (AddSubgroup.mem_map.1 z.2).choose_spec.2
    conv_rhs => rw [← hs]
    simp
    exact Subtype.ext h2
  simp only [AddSubgroup.mergedBicharacterOld, AddMonoidHom.zero_apply, add_zero]
  rw [show (AddSubgroup.mem_map.1 x.2).choose.1 = ⟨x, hx⟩ from Subtype.ext (lift x),
    show (AddSubgroup.mem_map.1 y.2).choose.1 = ⟨y, hy⟩ from Subtype.ext (lift y)]

end BrauerPicardBimoduleVariantChecks

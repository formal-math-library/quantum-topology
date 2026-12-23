import Canon.ClassicalLanglands.DModule.Linear
import Canon.DerivedGeometry.DModules

/-!
# Endomorphisms of `O_X` with its action of differential operators

An endomorphism of `O_X` that commutes with the differential operators is multiplication by its
value at `1`, so it is a scalar when that value is a constant, for instance when all global
functions are.

## Main results

* `ClassicalLanglands.bijective_smul_id_of_forall_value`: the endomorphisms are the scalars if their
  values at `1` are constants.
* `ClassicalLanglands.bijective_smul_id_structureModule`: the case of constant global functions.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry

noncomputable section

namespace ClassicalLanglands

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra

/-- If the endomorphisms of `O_X` as a D-module take `1` to constants, and `1 ≠ 0`, they are the
scalars. -/
theorem bijective_smul_id_of_forall_value [Nontrivial Γ(X.left, ⊤)]
    (hX : ∀ f : structureModule X ⟶ structureModule X, ∃ c : k,
      algebraMap k Γ(X.left, ⊤) c = f.val.app (op ⊤) (1 : Γ(X.left, ⊤))) :
    Function.Bijective fun c : k => c • 𝟙 (structureModule X) := by
  let ev (g : structureModule X ⟶ structureModule X) (U : (Opens X.left)ᵒᵖ) :
      Γ(X.left, U.unop) → Γ(X.left, U.unop) := fun t => g.val.app U t
  have hone : ∀ (c : k) (U : (Opens X.left)ᵒᵖ),
      ev (c • 𝟙 (structureModule X)) U 1 = algebraMap k Γ(X.left, U.unop) c := by
    intro c U
    refine (constantSmul_app c (𝟙 (structureModule X)) U _).trans ?_
    exact (Algebra.algebraMap_eq_smul_one (A := Γ(X.left, U.unop)) c).symm
  refine ⟨fun a b h => ?_, fun f => ?_⟩
  · exact (algebraMap k Γ(X.left, ⊤)).injective
      ((hone a (op ⊤)).symm.trans ((congrArg (fun g => ev g (op ⊤) 1) h).trans (hone b (op ⊤))))
  · obtain ⟨c, hc⟩ := hX f
    refine ⟨c, ?_⟩
    ext U s
    have hs (g : structureModule X ⟶ structureModule X) (t : Γ(X.left, U.unop)) :
        ev g U t = t * ev g U 1 := by
      let m : (differentialOperatorSheaf X).obj.obj U := mulOn X U.unop t
      have hm (z : Γ(X.left, U.unop)) :
          @HSMul.hSMul _ ((structureModule X).val.obj U) _ _ m z = (t * z : Γ(X.left, U.unop)) :=
        congrArg (fun w : Γ(X.left, U.unop) => w * z) (restrictSections_self X U.unop t)
      refine Eq.trans (congrArg (g.val.app U) ?_)
        (((g.val.app U).hom.map_smul m _).trans (hm (ev g U 1)))
      exact ((hm 1).trans (mul_one t)).symm
    have h₁ : ev f U 1 = algebraMap k Γ(X.left, U.unop) c := by
      refine Eq.trans (congrArg (ev f U)
        (map_one (restrictSections X (le_top : U.unop ≤ ⊤))).symm) ?_
      refine (PresheafOfModules.naturality_apply f.val (homOfLE (le_top : U.unop ≤ ⊤)).op
        (1 : Γ(X.left, ⊤))).trans ?_
      exact (congrArg (restrictSections X (le_top : U.unop ≤ ⊤)) hc.symm).trans
        ((restrictSections X (le_top : U.unop ≤ ⊤)).commutes c)
    change ev _ U s = ev f U s
    exact ((hs _ s).trans (congrArg (fun z : Γ(X.left, U.unop) => @id Γ(X.left, U.unop) s * z)
      ((hone c U).trans h₁.symm))).trans (hs f s).symm

/-- If every global function is a constant, and `1 ≠ 0`, the endomorphisms of `O_X` as a
D-module are the scalars. -/
theorem bijective_smul_id_structureModule [Nontrivial Γ(X.left, ⊤)]
    (hX : Function.Surjective (algebraMap k Γ(X.left, ⊤))) :
    Function.Bijective fun c : k => c • 𝟙 (structureModule X) :=
  bijective_smul_id_of_forall_value fun _ => hX _

end ClassicalLanglands

end

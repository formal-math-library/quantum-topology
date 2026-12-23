/-
A sectionwise criterion for short exact sequences of sheaves of modules on a space.
-/
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Short exact sequences of sheaves of modules

A complex `M₁ → M₂ → M₃` of sheaves of modules over a sheaf of rings on a topological space is
short exact when it is exact on sections at `M₁` and `M₂` and every section of `M₃` comes locally
from `M₂`.

## Main results

* `SheafOfModules.shortExact_of_sections`
-/

universe u

open CategoryTheory Limits Opposite TopologicalSpace

namespace SheafOfModules

variable {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}

/-- Sections that agree on the members of a cover are equal. -/
theorem eq_of_locally_eq (M : SheafOfModules.{u} R) {U : Opens T} {ι : Type u} (W : ι → Opens T)
    (hW : ∀ i, W i ≤ U) (hcover : U ≤ iSup W) (s t : M.val.obj (op U))
    (h : ∀ i, M.val.map (homOfLE (hW i)).op s = M.val.map (homOfLE (hW i)).op t) : s = t :=
  TopCat.Sheaf.eq_of_locally_eq' ⟨M.val.presheaf, M.isSheaf⟩ W U (fun i => homOfLE (hW i))
    hcover s t h

/-- A complex of sheaves of modules that is left exact on sections and locally surjective is
short exact. -/
theorem shortExact_of_sections (S : ShortComplex (SheafOfModules.{u} R))
    (hinj : ∀ U, Function.Injective (S.f.val.app U))
    (hker : ∀ U (s : S.X₂.val.obj U), S.g.val.app U s = 0 → ∃ r, S.f.val.app U r = s)
    (hsurj : ∀ (U : Opens T) (s : S.X₃.val.obj (op U)), ∀ x ∈ U, ∃ (W : Opens T) (h : W ≤ U),
      x ∈ W ∧ ∃ r, S.g.val.app (op W) r = S.X₃.val.map (homOfLE h).op s) :
    S.ShortExact := by
  have : Mono S.f := ⟨fun {Z} a b hab => SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U =>
    ModuleCat.hom_ext (LinearMap.ext fun z => hinj U
      (congrArg (fun q : Z ⟶ S.X₂ => q.val.app U z) hab)))⟩
  have : Epi S.g := ⟨fun {Z} a b hab => SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U =>
    ModuleCat.hom_ext (LinearMap.ext fun s => by
      obtain ⟨U⟩ := U
      choose W hW hx r hr using hsurj U s
      refine eq_of_locally_eq Z (fun x : {x // x ∈ U} => W x.1 x.2) (fun x => hW x.1 x.2)
        (fun x hxU => Opens.mem_iSup.2 ⟨⟨x, hxU⟩, hx x hxU⟩) _ _ fun x => ?_
      have e1 := PresheafOfModules.naturality_apply a.val (homOfLE (hW x.1 x.2)).op s
      have e2 := PresheafOfModules.naturality_apply b.val (homOfLE (hW x.1 x.2)).op s
      refine e1.symm.trans (Eq.trans ?_ e2)
      refine (congrArg (fun t => a.val.app _ t) (hr x.1 x.2).symm).trans
        (Eq.trans ?_ (congrArg (fun t => b.val.app _ t) (hr x.1 x.2)))
      exact congrArg (fun q : S.X₂ ⟶ Z => q.val.app (op (W x.1 x.2)) (r x.1 x.2)) hab))⟩
  refine ShortComplex.ShortExact.mk' ?_ inferInstance inferInstance
  refine S.exact_of_f_is_kernel (KernelFork.IsLimit.ofι' S.f S.zero fun {A} q hq => ?_)
  have hex : ∀ U (s : A.val.obj U), ∃ r, S.f.val.app U r = q.val.app U s := fun U s =>
    hker U _ (congrArg (fun t : A ⟶ S.X₃ => t.val.app U s) hq)
  choose l hl using hex
  exact ⟨⟨{
    app := fun U => ModuleCat.ofHom
      { toFun := l U
        map_add' := fun s t => hinj U (by rw [hl, map_add, map_add, hl, hl])
        map_smul' := fun c s => hinj U (by rw [hl, map_smul, RingHom.id_apply, map_smul, hl]) }
    naturality := fun {U V} i => ModuleCat.hom_ext (LinearMap.ext fun s => by
      apply hinj V
      refine (hl V _).trans ((PresheafOfModules.naturality_apply q.val i s).trans ?_)
      refine (congrArg (fun t => S.X₂.val.map i t) (hl U s)).symm.trans ?_
      exact (PresheafOfModules.naturality_apply S.f.val i (l U s)).symm) }⟩,
    SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext
      (LinearMap.ext fun s => hl U s))⟩

end SheafOfModules

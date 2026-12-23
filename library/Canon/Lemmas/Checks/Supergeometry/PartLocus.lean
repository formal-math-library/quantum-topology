/-
Parameters over which a bordism of dimension 0|1 lies in a part of the manifold.
-/
import Canon.Lemmas.Supergeometry.OddIsometries
import Canon.Supergeometry.EuclideanFieldTheory.Bordism
import Mathlib.Topology.Sets.Closeds

/-!
# Bordisms of dimension `0|1` in a part of the manifold

The parameters over which a bordism lies in a closed and open part of the manifold form a closed and
open set.  For the empty part they are those over which the bordism is empty.

## Main definitions

* `Supermanifold.EuclideanBordism.within`: this set.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold.EuclideanBordism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type u} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {S' S : Supermanifold.{u}} {f : Supermanifold.Hom S' S}
  {B' : EuclideanBordism I X S'} {B₁ B₂ B : EuclideanBordism I X S} {P : Clopens X}

variable (P) in
/-- The parameters over which a bordism lies in `P`. -/
def within (B : EuclideanBordism I X S) : Clopens S.space where
  carrier := (B.proj.toContinuousMap '' (B.toTarget.toContinuousMap ⁻¹' (Pᶜ : Clopens X)))ᶜ
  isClopen' := by
    have h := (Pᶜ : Clopens X).isClopen.preimage B.toTarget.toContinuousMap.continuous
    exact ⟨(B.isLocalHomeomorph_proj.isOpenMap _ h.2).isClosed_compl,
      (B.isProperMap.isClosedMap _ h.1).isOpen_compl⟩

theorem mem_within {s : S.space} : s ∈ B.within P ↔
    ∀ x, B.proj.toContinuousMap x = s → B.toTarget.toContinuousMap x ∈ P :=
  ⟨fun h x e => not_not.1 fun hx => h ⟨x, hx, e⟩, fun h ⟨x, hx, e⟩ => hx (h x e)⟩

theorem Hom.mem_within (h : Hom f B' B) (s : S'.space) :
    s ∈ B'.within P ↔ f.toContinuousMap s ∈ B.within P := by
  rw [EuclideanBordism.mem_within, EuclideanBordism.mem_within]
  have ht x : B.toTarget.toContinuousMap (h.map.toContinuousMap x) =
      B'.toTarget.toContinuousMap x :=
    congrArg (fun F : SheafMap I X B'.total => F.toContinuousMap x) h.toTarget_comp
  have hp x : B.proj.toContinuousMap (h.map.toContinuousMap x) =
      f.toContinuousMap (B'.proj.toContinuousMap x) :=
    congrArg (fun g : Supermanifold.Hom B'.total S => g.toContinuousMap x) h.proj_comp
  refine ⟨fun hs y e => ?_, fun hs x e => ht x ▸ hs _ ((hp x).trans (congrArg _ e))⟩
  obtain ⟨x, ⟨hx, rfl⟩, -⟩ := h.existsUnique s y e
  exact (ht x).symm ▸ hs x hx

theorem Union.within_eq (w : Union B₁ B₂ B) : B.within P = B₁.within P ⊓ B₂.within P := by
  ext s
  change s ∈ B.within P ↔ s ∈ B₁.within P ∧ s ∈ B₂.within P
  have h₁ x : B.proj.toContinuousMap (w.left.map.toContinuousMap x) = B₁.proj.toContinuousMap x :=
    congrArg (fun g : Supermanifold.Hom B₁.total S => g.toContinuousMap x) w.left.proj_comp
  have h₂ x : B.proj.toContinuousMap (w.right.map.toContinuousMap x) = B₂.proj.toContinuousMap x :=
    congrArg (fun g : Supermanifold.Hom B₂.total S => g.toContinuousMap x) w.right.proj_comp
  have t₁ x : B.toTarget.toContinuousMap (w.left.map.toContinuousMap x) =
      B₁.toTarget.toContinuousMap x :=
    congrArg (fun F : SheafMap I X B₁.total => F.toContinuousMap x) w.isUnion.2.1
  have t₂ x : B.toTarget.toContinuousMap (w.right.map.toContinuousMap x) =
      B₂.toTarget.toContinuousMap x :=
    congrArg (fun F : SheafMap I X B₂.total => F.toContinuousMap x) w.isUnion.2.2
  rw [mem_within, mem_within, mem_within]
  refine ⟨fun h => ⟨fun x e => t₁ x ▸ h _ ((h₁ x).trans e), fun x e => t₂ x ▸ h _ ((h₂ x).trans e)⟩,
    fun h => w.isUnion.1.2.forall.2 ?_⟩
  rintro (x | x) e
  exacts [(t₁ x).symm ▸ h.1 x ((h₁ x).symm.trans e), (t₂ x).symm ▸ h.2 x ((h₂ x).symm.trans e)]

theorem within_eq_top (h : IsEmpty B.total.space) : B.within P = ⊤ :=
  top_unique fun _ _ => mem_within.2 fun x => h.elim x

end Supermanifold.EuclideanBordism

end

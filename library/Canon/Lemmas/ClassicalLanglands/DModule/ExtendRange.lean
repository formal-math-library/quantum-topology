/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.OpenRestriction
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Submodule
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Extending a submodule on an open subset

For sheaves of modules `K`, `M` on a space and a monomorphism `s` from `K` to `M` over an open
subset `W`, the sections of `M` whose restriction to `W` lies in the range of `s` form a subsheaf
of modules: the largest one that agrees with `s` on `W`.

## Main results

* `SheafOfModules.extendRange`, `SheafOfModules.extendRangeι`
* `SheafOfModules.eq_zero_of_extendRangeι_eq_zero`, `SheafOfModules.epi_of_epi_extendRangeι`
-/

universe u

noncomputable section

open CategoryTheory TopologicalSpace Opposite

namespace SheafOfModules

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {K M : SheafOfModules.{u} R} {W : Opens X} (s : K.over W ⟶ M.over W)

/-- The component on an open inside `W` of a map over `W`. -/
def overApp {V : Opens X} (hV : V ≤ W) (x : K.val.obj (op V)) : M.val.obj (op V) :=
  s.val.app (op (Over.mk (homOfLE hV))) x

theorem overApp_add {V : Opens X} (hV : V ≤ W) (x y : K.val.obj (op V)) :
    overApp s hV (x + y) = overApp s hV x + overApp s hV y :=
  map_add (s.val.app (op (Over.mk (homOfLE hV)))).hom x y

theorem overApp_zero {V : Opens X} (hV : V ≤ W) : overApp s hV 0 = 0 :=
  map_zero (s.val.app (op (Over.mk (homOfLE hV)))).hom

theorem overApp_smul {V : Opens X} (hV : V ≤ W) (r : R.obj.obj (op V)) (x : K.val.obj (op V)) :
    overApp s hV (r • x) = r • overApp s hV x := by
  exact (s.val.app (op (Over.mk (homOfLE hV)))).hom.map_smul r x

/-- The components of a map over `W` commute with restriction. -/
theorem overApp_map {V V' : Opens X} (hV : V ≤ W) (hV' : V' ≤ W) (h : V' ≤ V)
    (x : K.val.obj (op V)) :
    M.val.map (homOfLE h).op (overApp s hV x) = overApp s hV' (K.val.map (homOfLE h).op x) :=
  (PresheafOfModules.naturality_apply s.val
    (Over.homMk (U := Over.mk (homOfLE hV')) (V := Over.mk (homOfLE hV)) (homOfLE h)).op x).symm

/-- A monomorphism over `W` is injective on sections. -/
theorem overApp_injective [Mono s] {V : Opens X} (hV : V ≤ W) :
    Function.Injective (overApp s hV) :=
  have : Mono s.val := inferInstanceAs (Mono ((forget (R.over W)).map s))
  PresheafOfModules.injective_of_mono s.val (op (Over.mk (homOfLE hV)))

/-- The sections whose restriction to `W` is in the range of a map over `W`. -/
def extendRangeSubmodule : M.val.Submodule where
  obj V :=
    { carrier := {m | ∃ x, overApp s (inf_le_right : V.unop ⊓ W ≤ W) x =
        M.val.map (homOfLE (inf_le_left : V.unop ⊓ W ≤ V.unop)).op m}
      add_mem' := by
        rintro m m' ⟨x, hx⟩ ⟨x', hx'⟩
        exact ⟨x + x', by rw [overApp_add, hx, hx', map_add]; rfl⟩
      zero_mem' := ⟨0, by rw [overApp_zero, map_zero]; rfl⟩
      smul_mem' := by
        rintro r m ⟨x, hx⟩
        exact ⟨R.obj.map (homOfLE (inf_le_left : V.unop ⊓ W ≤ V.unop)).op r • x, by
          rw [overApp_smul, hx, PresheafOfModules.map_smul]; rfl⟩ }
  map {V V'} f := by
    rintro m ⟨x, hx⟩
    refine ⟨K.val.map (homOfLE (inf_le_inf_right W f.unop.le)).op x, ?_⟩
    refine (overApp_map s (inf_le_right : V.unop ⊓ W ≤ W) (inf_le_right : V'.unop ⊓ W ≤ W)
      (inf_le_inf_right W f.unop.le) x).symm.trans ?_
    rw [hx]
    exact res_res M _ _ f (homOfLE (inf_le_left : V'.unop ⊓ W ≤ V'.unop)).op m

/-- The sheaf of abelian groups underlying a sheaf of modules. -/
def abSheaf (N : SheafOfModules.{u} R) : TopCat.Sheaf AddCommGrpCat.{u} X :=
  ⟨N.val.presheaf, N.isSheaf⟩

variable [Mono s]

/-- The extended range is a subsheaf. -/
theorem isSheaf_extendRangeSubmodule :
    Presheaf.IsSheaf (Opens.grothendieckTopology X)
      (extendRangeSubmodule s).toPresheafOfModules.presheaf := by
  change TopCat.Presheaf.IsSheaf (X := X) _
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  obtain ⟨m, hm, huniq⟩ := (abSheaf M).existsUnique_gluing' U (iSup U)
    (fun i => homOfLE (le_iSup U i)) le_rfl
    (fun i => (sf i).1) (fun i j => congrArg Subtype.val (hsf i j))
  have hmem : m ∈ (extendRangeSubmodule s).obj (op (iSup U)) := by
    choose x hx using fun i => (sf i).2
    have hle : ∀ i, U i ⊓ W ≤ iSup U ⊓ W := fun i => inf_le_inf_right W (le_iSup U i)
    have key : ∀ (i : ι) (V : Opens X) (hV : V ≤ U i ⊓ W),
        overApp s (hV.trans inf_le_right) (K.val.map (homOfLE hV).op (x i)) =
          M.val.map (homOfLE (hV.trans (inf_le_left.trans (le_iSup U i)))).op m := fun i V hV => by
      refine (overApp_map s (inf_le_right : U i ⊓ W ≤ W) (hV.trans inf_le_right) hV (x i)).symm.trans
        ?_
      refine (congrArg (M.val.map (homOfLE hV).op) ((hx i).trans
        (congrArg (M.val.map (homOfLE inf_le_left).op) (hm i).symm))).trans ?_
      exact (congrArg (M.val.map (homOfLE hV).op) (PresheafOfModules.map_comp_apply M.val
        (homOfLE (le_iSup U i)).op (homOfLE (inf_le_left : U i ⊓ W ≤ U i)).op m).symm).trans
          (PresheafOfModules.map_comp_apply M.val _ (homOfLE hV).op m).symm
    obtain ⟨y, hy, -⟩ := (abSheaf K).existsUnique_gluing' (fun i => U i ⊓ W)
      (iSup U ⊓ W) (fun i => homOfLE (hle i)) (by rw [iSup_inf_eq]) x (fun i j => by
        refine overApp_injective s (inf_le_left.trans inf_le_right) ?_
        exact (key i _ inf_le_left).trans (key j _ inf_le_right).symm)
    refine ⟨y, (abSheaf M).eq_of_locally_eq' (fun i => U i ⊓ W)
      (iSup U ⊓ W) (fun i => homOfLE (hle i)) (by rw [iSup_inf_eq]) _ _ fun i => ?_⟩
    refine (overApp_map s (inf_le_right : iSup U ⊓ W ≤ W) (inf_le_right : U i ⊓ W ≤ W) (hle i)
      y).trans ?_
    rw [show K.val.map (homOfLE (hle i)).op y = x i from hy i, hx i, ← hm i]
    exact res_res M _ _ _ _ m
  refine ⟨⟨m, hmem⟩, fun i => Subtype.ext (hm i), fun t ht => Subtype.ext ?_⟩
  exact huniq t.1 fun i => congrArg Subtype.val (ht i)

/-- The largest subsheaf of modules agreeing on `W` with a monomorphism over `W`. -/
def extendRange : SheafOfModules.{u} R where
  val := (extendRangeSubmodule s).toPresheafOfModules
  isSheaf := isSheaf_extendRangeSubmodule s

/-- The inclusion of the extended range. -/
def extendRangeι : extendRange s ⟶ M :=
  ⟨(extendRangeSubmodule s).ι⟩

instance : Mono (extendRangeι s) :=
  (forget R).mono_of_mono_map (inferInstanceAs (Mono (extendRangeSubmodule s).ι))

/-- A map over `W` whose extended range vanishes is zero. -/
theorem eq_zero_of_extendRangeι_eq_zero (h : extendRangeι s = 0) : s = 0 := by
  ext ⟨T⟩ x
  have hT : T.left ≤ W := leOfHom T.hom
  have hx : overApp s hT x ∈ (extendRangeSubmodule s).obj (op T.left) :=
    ⟨K.val.map (homOfLE inf_le_left).op x, (overApp_map s hT inf_le_right inf_le_left x).symm⟩
  exact congr(($h).val.app (op T.left) ⟨_, hx⟩)

/-- A map over `W` is an epimorphism if every section has extended range. -/
theorem epi_of_surjective_extendRangeι
    (h : ∀ V : Opens X, Function.Surjective ((extendRangeι s).val.app (op V))) : Epi s := by
  refine ⟨fun {P} g g' e => ?_⟩
  ext ⟨T⟩ m
  have hT : T.left ≤ W := leOfHom T.hom
  obtain ⟨⟨m, x, hx⟩, rfl⟩ := h T.left m
  have hsurj : s.val.app (op T) (K.val.map (homOfLE (le_inf le_rfl hT)).op x) = m := by
    change overApp s hT _ = m
    refine (overApp_map s (inf_le_right : T.left ⊓ W ≤ W) hT (le_inf le_rfl hT) x).symm.trans ?_
    rw [hx]
    exact ((PresheafOfModules.map_comp_apply M.val _ _ m).symm.trans
      (congrArg (fun f => M.val.map f m) (Subsingleton.elim _ (𝟙 _)))).trans
        (ConcreteCategory.congr_hom (M.val.map_id _) m)
  change g.val.app (op T) m = g'.val.app (op T) m
  rw [← hsurj]
  exact congr(($e).val.app (op T) _)

end SheafOfModules

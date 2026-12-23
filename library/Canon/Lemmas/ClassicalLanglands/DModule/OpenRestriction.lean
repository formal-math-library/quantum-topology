/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Sites.Spaces
import Mathlib.CategoryTheory.Functor.EpiMono

/-!
# Restricting sheaves of modules to an open subset

For a sheaf of rings on a space and an open subset `W`, restriction `M ↦ M.over W` keeps
monomorphisms and epimorphisms; it kills `M` iff all sections of `M` inside `W` vanish. A sheaf
whose sections are determined by their restrictions to `W` receives no non-zero map from a sheaf
that vanishes on `W`; if moreover they all extend, maps over `W` into it extend.

## Main results

* `SheafOfModules.isZero_over_iff`
* `SheafOfModules.eq_zero_of_isZero_over`
* `SheafOfModules.exists_over_map_eq`
-/

universe u

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

namespace SheafOfModules

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {K B : SheafOfModules.{u} R} (W : Opens X)

/-- Restriction to an open subset is a left adjoint. -/
instance isLeftAdjoint_overFunctor : (overFunctor R W).IsLeftAdjoint :=
  ⟨⟨_, ⟨overPushforwardOverAdj W⟩⟩⟩

/-- Restriction to an open subset is additive. -/
instance additive_overFunctor : (overFunctor R W).Additive where
  map_add := rfl

/-- Restriction to an open subset keeps monomorphisms. -/
instance preservesMonomorphisms_overFunctor : (overFunctor R W).PreservesMonomorphisms where
  preserves {M N} f _ := by
    have : Mono f.val := inferInstanceAs (Mono ((forget R).map f))
    have hinj := fun V => PresheafOfModules.injective_of_mono f.val (op V)
    refine ⟨fun {P} g h e => ?_⟩
    ext ⟨V⟩ s
    exact hinj V.left congr(($e).val.app (op V) s)

variable {W}

/-- Restricting twice is restricting once. -/
theorem res_res (M : SheafOfModules.{u} R) {U V V' U' : (Opens X)ᵒᵖ} (a : U ⟶ V) (b : V ⟶ U')
    (a' : U ⟶ V') (b' : V' ⟶ U') (s : M.val.obj U) :
    M.val.map b (M.val.map a s) = M.val.map b' (M.val.map a' s) := by
  rw [← PresheafOfModules.map_comp_apply, ← PresheafOfModules.map_comp_apply,
    Subsingleton.elim (a ≫ b) (a' ≫ b')]

/-- A sheaf of modules restricts to zero exactly when it has no non-zero section inside the
open subset. -/
theorem isZero_over_iff (M : SheafOfModules.{u} R) :
    IsZero (M.over W) ↔ ∀ V ≤ W, Subsingleton (M.val.obj (op V)) := by
  rw [IsZero.iff_id_eq_zero]
  constructor
  · intro h V hV
    refine subsingleton_of_forall_eq 0 fun s => ?_
    exact congr(($h).val.app (op (Over.mk (homOfLE hV))) s)
  · intro h
    ext ⟨V⟩ s
    exact (h V.left (leOfHom V.hom)).elim _ _

/-- A map into a sheaf whose sections are determined on `W` is zero if its source vanishes
on `W`. -/
theorem eq_zero_of_isZero_over
    (hB : ∀ V : Opens X, Function.Injective
      (B.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op))
    (hK : IsZero (K.over W)) (f : K ⟶ B) : f = 0 := by
  ext ⟨V⟩ s
  refine hB V ?_
  have := (isZero_over_iff K).1 hK (V ⊓ W) inf_le_right
  rw [← PresheafOfModules.naturality_apply]
  have h0 : K.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op s = 0 :=
    @Subsingleton.elim _ this _ _
  refine ((congrArg _ h0).trans (map_zero (f.val.app (op (V ⊓ W))).hom)).trans ?_
  exact (map_zero (B.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op).hom).symm

/-- A map over `W` into a sheaf whose sections extend uniquely from `W` comes from a global
map. -/
theorem exists_over_map_eq
    (hB : ∀ V : Opens X, Function.Bijective
      (B.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op))
    (g : K.over W ⟶ B.over W) : ∃ f : K ⟶ B, f.over W = g := by
  -- the component of `g` on an open inside `W`
  let T (V : Opens X) : Over W := Over.mk (homOfLE (inf_le_right : V ⊓ W ≤ W))
  let g' (V : Opens X) : K.val.obj (op (V ⊓ W)) → B.val.obj (op (V ⊓ W)) :=
    fun s => g.val.app (op (T V)) s
  have g'_map {V V' : Opens X} (h : V' ≤ V) (s : K.val.obj (op (V ⊓ W))) :
      B.val.map (homOfLE (inf_le_inf_right W h)).op (g' V s) =
        g' V' (K.val.map (homOfLE (inf_le_inf_right W h)).op s) :=
    (PresheafOfModules.naturality_apply g.val
      (Over.homMk (U := T V') (V := T V) (homOfLE (inf_le_inf_right W h))).op s).symm
  let e (V : Opens X) := Equiv.ofBijective _ (hB V)
  let φ (V : Opens X) (s : K.val.obj (op V)) : B.val.obj (op V) :=
    (e V).symm (g' V (K.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op s))
  have hφ (V : Opens X) (s : K.val.obj (op V)) :
      B.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op (φ V s) =
        g' V (K.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op s) :=
    (e V).apply_symm_apply _
  let f : K ⟶ B := ⟨PresheafOfModules.homMk
    { app := fun V => AddCommGrpCat.ofHom (AddMonoidHom.mk' (φ V.unop) fun s t => (hB V.unop).1 (by
        rw [map_add, hφ, hφ, hφ, map_add]
        exact map_add (g.val.app (op (T V.unop))).hom _ _))
      naturality := fun V V' i => by
        ext s
        refine (hB V'.unop).1 ?_
        change B.val.presheaf.map _ (φ V'.unop (K.val.presheaf.map i s)) =
          B.val.presheaf.map _ (B.val.presheaf.map i (φ V.unop s))
        refine (hφ V'.unop (K.val.map i s)).trans (Eq.trans ?_ (res_res B
          (homOfLE (inf_le_left : V.unop ⊓ W ≤ V.unop)).op
          (homOfLE (inf_le_inf_right W i.unop.le)).op i
          (homOfLE (inf_le_left : V'.unop ⊓ W ≤ V'.unop)).op (φ V.unop s)))
        refine Eq.trans ?_ (congrArg (B.val.map (homOfLE (inf_le_inf_right W i.unop.le)).op)
          (hφ V.unop s)).symm
        refine Eq.trans ?_ (g'_map i.unop.le _).symm
        exact congrArg (g' V'.unop) (res_res K i _ _ _ s) }
    fun V r s => (hB V.unop).1 (by
      change B.val.map _ (φ V.unop (r • s)) = B.val.map _ (r • φ V.unop s)
      rw [hφ, PresheafOfModules.map_smul, PresheafOfModules.map_smul, hφ]
      exact map_smul (g.val.app (op (T V.unop))).hom _ _)⟩
  refine ⟨f, ?_⟩
  ext ⟨V⟩ s
  refine (hB V.left).1 ?_
  refine (hφ V.left s).trans ?_
  exact (PresheafOfModules.naturality_apply g.val
    (Over.homMk (U := T V.left) (V := V) (homOfLE (inf_le_left : V.left ⊓ W ≤ V.left))).op s)

end SheafOfModules
